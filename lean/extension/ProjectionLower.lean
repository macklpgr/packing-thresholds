import FiniteDirections

/-! Transferring finite projection inequalities to packing dimensions. -/

noncomputable section
open Set MeasureTheory Filter Real
namespace Packing

lemma rate_eventually (c : ℝ) : ∀ᶠ n : ℕ in atTop, c < rate n := by
  have h : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (c / log 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (div_lt_iff₀ h).mp (hN.trans_le (by exact_mod_cast hn))

lemma sample_large {v : ℝ} (hv : 0 < v) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, v * 2^n ≤ (D : ℝ) → K < D := by
  filter_upwards [rate_eventually (log ((K : ℝ) + 1) - log v)] with n hn D hd
  have hlog : log ((K : ℝ) + 1) < log (v * 2^n) := by
    rw [log_mul hv.ne' (by positivity), log_pow]
    unfold rate at hn
    linarith
  have hlt : (K : ℝ) + 1 < v * 2^n :=
    lt_of_not_ge fun h => hlog.not_ge (log_le_log (by positivity) h)
  exact_mod_cast (show (K : ℝ) < D by linarith)

lemma sample_ratio {v C a b : ℝ} (hv : 0 < v) (hc : 0 < C)
    (hab : a < b) (hb : 0 ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∀ D M : ℕ, 1 < D → 0 < M → v * 2^n ≤ (D : ℝ) →
      (M : ℝ) ≤ C * exp (a * rate n) → log M / log D < b := by
  filter_upwards [rate_eventually ((log C - b * log v) / (b - a))] with n hn D M hd hm hD hM
  have he := (div_lt_iff₀ (sub_pos.mpr hab)).mp hn
  have h1 := log_le_log (by positivity : 0 < v * 2^n) hD
  have h2 := log_le_log (by positivity : 0 < (M : ℝ)) hM
  rw [log_mul hv.ne' (by positivity), log_pow] at h1
  rw [log_mul hc.ne' (exp_pos _).ne', log_exp] at h2
  apply (div_lt_iff₀ (log_pos (by exact_mod_cast hd : (1:ℝ) < D))).mpr
  change log v + rate n ≤ _ at h1
  linarith only [he, h2, mul_le_mul_of_nonneg_left h1 hb]

/-- All coordinates are approximated from above by the *same* configuration.
The first-coordinate count can be required to exceed any prescribed cutoff. -/
theorem simultaneous_ratios (T : Finset ℝ) (ht : ∀ t ∈ T, ∃ r : ℚ, (r : ℝ) = t)
    (F : ℝ → ℝ) {E : Set ℝ} (he : E ⊆ Icc (0:ℝ) 1) (hE : volume E ≠ 0)
    (b : ℝ → ℝ) (hb : ∀ t ∈ T, packDim (graphProj F t '' E) < b t) (K : ℕ) :
    ∃ P : Cloud, max 1 K < inputs P ∧
      ∀ t ∈ T, log (outputs P t) / log (inputs P) < b t := by
  let a := fun t => (packDim (graphProj F t '' E) + b t) / 2
  have ha : ∀ t ∈ T, packDim (graphProj F t '' E) < a t :=
    fun t h => by unfold a; linarith [hb t h]
  obtain ⟨A, hA, hp, hu⟩ := common_piece T (graphProj F) a hE ha
  have hA' := hA.trans he
  have hv : 0 < volume.real A :=
    ENNReal.toReal_pos hp (ne_of_lt ((measure_mono hA').trans_lt (by simp [Real.volume_Icc])))
  have hall : ∀ᶠ n : ℕ in atTop, ∀ t ∈ T, ∀ P : Cloud,
      (↑P : Set (ℝ × ℝ)) ⊆ rounded F n '' A → 1 < inputs P →
      volume.real A * 2^n ≤ (inputs P : ℝ) →
      log (outputs P t) / log (inputs P) < b t := by
    apply (eventually_all_finset T).mpr
    intro t h
    obtain ⟨C, hc, hC⟩ := rounded_count (ht t h) (hu t h)
    have hab : a t < b t := by unfold a; linarith [hb t h]
    have hbt := (packDim_bounds _).1.trans (hb t h).le
    filter_upwards [sample_ratio hv hc hab hbt] with n hn P hs hd hD
    exact hn _ _ hd (outputs_pos hd _) hD (hC n P hs)
  obtain ⟨n, hn, hl⟩ := (hall.and (sample_large hv (max 1 K))).exists
  obtain ⟨P, hs, hD⟩ := dyadic_sample F hA' n
  have hd := hl _ hD
  exact ⟨P, hd, fun t h => hn t h P hs ((le_max_left ..).trans_lt hd) hD⟩

/-- The lower bound of Theorem 1(3), without regularity or modulus hypotheses. -/
theorem packing_projection_lower (T : Finset ℝ) (hne : T.Nonempty)
    (ht : ∀ t ∈ T, ∃ r : ℚ, (r : ℝ) = t)
    (F : ℝ → ℝ) {E : Set ℝ} (he : E ⊆ Icc (0:ℝ) 1) (hE : volume E ≠ 0) :
    finiteExponent T ≤ T.sup' hne (fun t => packDim (graphProj F t '' E)) := by
  by_contra! h
  obtain ⟨P, hp, hP⟩ := simultaneous_ratios T ht F he hE (fun _ => finiteExponent T)
    (fun t ht' => (Finset.le_sup' (fun t => packDim (graphProj F t '' E)) ht').trans_lt h) 1
  obtain ⟨t, hmem, heq⟩ := T.exists_mem_eq_sup hne (outputs P)
  have hl := exponent_le T ((le_max_left ..).trans_lt hp)
  rw [heq] at hl
  exact (hP t hmem).not_ge hl

#print axioms simultaneous_ratios
#print axioms packing_projection_lower

end Packing
