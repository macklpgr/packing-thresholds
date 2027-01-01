import ContinuousRadix
import StrictExponent

/-! Theorem 1(3), the minimum over measurable input sets of positive length.
The minimizer here uses extension across deleted strips. -/

noncomputable section
namespace Packing
open Finset MeasureTheory Real

lemma common_denominator (T : Finset ℝ) (ht : ∀ t ∈ T, ∃ r : ℚ, (r : ℝ) = t) :
    ∃ q : ℝ, 0 < q ∧ ∃ p : ℝ → ℤ, ∀ t ∈ T, (p t : ℝ) = q*t := by
  have hex (t : ℝ) : ∃ r : ℚ, t ∈ T → (r : ℝ) = t := by
    by_cases h : t ∈ T
    · obtain ⟨r,hr⟩ := ht t h
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0,by simp [h]⟩
  choose r hr using hex
  let Q := ∏ t ∈ T, (r t).den
  have hQ : 0 < Q := prod_pos (fun t _ => (r t).den_pos)
  refine ⟨Q,by positivity,fun t => (↑(Q / (r t).den) : ℤ) * (r t).num, fun t h => ?_⟩
  have he : Q / (r t).den * (r t).den = Q :=
    Nat.div_mul_cancel (dvd_prod_of_mem (fun s => (r s).den) h)
  have he' : ((Q / (r t).den : ℕ) : ℝ) * (r t).den = Q := by exact_mod_cast he
  have hd : (0:ℝ) < (r t).den := by exact_mod_cast (r t).den_pos
  have hrat := hr t h
  rw [Rat.cast_def] at hrat
  simp only [Int.cast_mul, Int.cast_natCast]
  conv_rhs => rw [← hrat, ← he']
  field_simp

lemma scale_exponent (T : Finset ℝ) {p : ℝ → ℤ} {q : ℝ}
    (hp : ∀ t ∈ T, (p t : ℝ) = q*t) :
    finiteExponent (realSlopes (T.image p)) ≤ finiteExponent T := by
  obtain ⟨A, ha, _, _⟩ := line_cloud 0
  refine le_csInf ⟨_,A,by omega,rfl⟩ ?_
  rintro _ ⟨P,hd,rfl⟩
  let f := fun z : ℝ × ℝ => (z.1, q*z.2)
  let Q := P.image f
  have hD : inputs Q = inputs P := by simp [inputs,Q,image_image,Function.comp_def,f]
  have hM : (realSlopes (T.image p)).sup (outputs Q) ≤ T.sup (outputs P) := by
    apply Finset.sup_le
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hi
    apply le_trans _ (le_sup (f := outputs P) hs)
    unfold outputs Q
    have he : proj (p s) ∘ f = (fun u : ℝ => q * u) ∘ proj s := by
      funext z
      simp only [Function.comp_apply, proj, f, hp s hs]
      ring
    rw [image_image, he, ← image_image]
    exact card_image_le
  apply (exponent_le _ (P := Q) (by rwa [hD])).trans
  rw [hD]
  apply div_le_div_of_nonneg_right _ (log_natCast_nonneg _)
  by_cases h : (realSlopes (T.image p)).sup (outputs Q) = 0
  · rw [h, Nat.cast_zero, log_zero]
    exact log_natCast_nonneg _
  exact log_le_log (by positivity) (by exact_mod_cast hM)

/-- Attainment with (1) on a positive-length measurable input set. -/
theorem continuous_attainment (T : Finset ℝ) (hne : T.Nonempty)
    (ht : ∀ t ∈ T, ∃ r : ℚ, (r : ℝ) = t) {Φ : ℕ → ℝ}
    (hΦ : Monotone Φ) (h1 : ∀ n, 1 ≤ Φ n) (hs : Summable (fun n => 1 / Φ n)) :
    ∃ F : ℝ → ℝ, Controlled Φ F ∧ ∃ E ⊆ Set.Icc (0:ℝ) 1, MeasurableSet E ∧
      volume E ≠ 0 ∧ T.sup' hne (fun t => packDim (graphProj F t '' E)) = finiteExponent T := by
  obtain ⟨q,hq,p,hp⟩ := common_denominator T ht
  obtain ⟨F, ⟨hF,C,hC,hmod⟩, E, he, hm, hv, hbox⟩ :=
    continuous_integer_upper (T.image p) (hne.image p) hΦ h1 hs
  let G := fun x => F x / q
  have he' := he.trans Set.Ico_subset_Icc_self
  refine ⟨G, ⟨hF.div_const q, C/q, by positivity, ?_⟩, E,he',hm,hv,
    le_antisymm (sup'_le _ _ ?_) (packing_projection_lower T hne ht G he' hv)⟩
  · intro n x y hxy
    unfold G
    rw [← sub_div, abs_div, abs_of_pos hq]
    apply (div_le_div_of_nonneg_right (hmod n x y hxy) hq.le).trans
    exact le_of_eq (by ring)
  · intro t h
    have heq : graphProj G t = fun x => (1/q) * graphProj F (p t) x := by
      funext x
      unfold graphProj G
      rw [hp t h]
      field_simp
    rw [heq]
    exact (hbox _ (mem_image_of_mem _ h) _).trans (scale_exponent T hp)

def attainable (T : Finset ℝ) (hne : T.Nonempty) (Φ : ℕ → ℝ) : Set ℝ :=
  {a | ∃ F : ℝ → ℝ, Controlled Φ F ∧ ∃ E ⊆ Set.Icc (0:ℝ) 1, MeasurableSet E ∧
    volume E ≠ 0 ∧ T.sup' hne (fun t => packDim (graphProj F t '' E)) = a}

theorem packing_minimum (T : Finset ℝ) (hT : 3 ≤ T.card)
    (ht : ∀ t ∈ T, ∃ r : ℚ, (r : ℝ) = t) {Φ : ℕ → ℝ}
    (hΦ : Monotone Φ) (h1 : ∀ n, 1 ≤ Φ n) (hs : Summable (fun n => 1 / Φ n)) :
    IsLeast (attainable T (card_pos.mp (by omega)) Φ) (finiteExponent T) ∧
      finiteExponent T < 1 - 1 / (T.card:ℝ) := by
  refine ⟨⟨continuous_attainment T _ ht hΦ h1 hs, ?_⟩, exponent_strict T hT⟩
  rintro _ ⟨F,_,E,he,_,hv,rfl⟩
  exact packing_projection_lower T _ ht F he hv

#print axioms continuous_attainment
#print axioms packing_minimum

end Packing
