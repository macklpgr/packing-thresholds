import Variation

/-! Case I of Section 3. A finite-horizon maximal inequality with
random normalization fixed by the starting prefix. -/

noncomputable section
namespace Packing

variable (X : ℕ → ℝ → ℝ) (i : ℕ) (δ : ℝ)

/-- The normalized displacement from the starting slope reaches δ by j. -/
def Hit (j : ℕ) (x : ℝ) : Prop :=
  ∃ k, i ≤ k ∧ k ≤ j ∧ δ ≤ change (X i x) (X k x)

private def payoff (j : ℕ) (x : ℝ) :=
  flag (Hit X i δ j x) * (change (X i x) (X j x) - δ)

private def bet (j : ℕ) (x : ℝ) :=
  flag (Hit X i δ j x) * (direction (X j x - X i x) / (1 + |X i x|))

variable {X i δ} {j : ℕ} {x : ℝ}

lemma Fair.hit_prefix (H : Fair X) (hij : i ≤ j) :
    Prefix j (fun x => flag (Hit X i δ j x)) := by
  intro x y he
  apply congrArg flag
  unfold Hit
  rw [((H.adapted i).later hij) he]
  apply propext
  apply exists_congr
  intro k
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hk
  rw [(H.adapted k).later hk he]

private lemma payoff_prefix (H : Fair X) (hij : i ≤ j) :
    Prefix j (payoff X i δ j) :=
  (H.hit_prefix hij).pair (((H.adapted i).later hij).pair (H.adapted j)
    (fun s t => change s t - δ)) (· * ·)

private lemma bet_prefix (H : Fair X) (hij : i ≤ j) :
    Prefix j (bet X i δ j) :=
  (H.hit_prefix hij).pair (((H.adapted i).later hij).pair (H.adapted j)
    (fun s t => direction (t - s) / (1 + |s|))) (· * ·)

private lemma payoff_step :
    payoff X i δ j x + bet X i δ j x * (X (j+1) x - X j x) ≤ payoff X i δ (j+1) x := by
  unfold payoff bet
  by_cases hh : Hit X i δ j x
  · have hh' : Hit X i δ (j+1) x := by
      obtain ⟨k, hk, hk', hs⟩ := hh
      exact ⟨k, hk, Nat.le_succ_of_le hk', hs⟩
    simp only [flag, hh, hh', ↓reduceIte, one_mul, change]
    rw [div_mul_eq_mul_div]
    have hs : |X j x - X i x| + direction (X j x - X i x) * (X (j+1) x - X j x) ≤
        |X (j+1) x - X i x| := by
      linarith only [direction_self (X j x - X i x),
        direction_le (X j x - X i x) (X (j+1) x - X i x)]
    have hd := div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 1 + |X i x|)
    rw [add_div] at hd
    linarith only [hd]
  · by_cases hh' : Hit X i δ (j+1) x
    · have hδ : δ ≤ change (X i x) (X (j+1) x) := by
        obtain ⟨k, hk, hk', hs⟩ := hh'
        have he : k = j+1 := by
          by_contra hn
          exact hh ⟨k, hk, by omega, hs⟩
        exact he ▸ hs
      simp [flag, hh, hh', hδ]
    · simp [flag, hh, hh']

private lemma payoff_nonneg (H : Fair X) (hij : i ≤ j) :
    0 ≤ avg (payoff X i δ j) := by
  induction hij with
  | refl =>
    rw [← avg_const 0]
    apply avg_le intervalIntegrable_const (payoff_prefix H le_rfl).integrable
    intro x _
    by_cases hh : Hit X i δ i x
    · have h : δ ≤ change (X i x) (X i x) := by
        obtain ⟨k, hk, hk', hs⟩ := hh
        rwa [le_antisymm hk' hk] at hs
      simp [payoff, flag, hh, h]
    · simp [payoff, flag, hh]
  | @step k hk ih =>
    have hw := bet_prefix (δ := δ) H hk
    have hu := (payoff_prefix (δ := δ) H hk).integrable
    have hv := ((hw.later k.le_succ).pair (H.diff_prefix k) (· * ·)).integrable
    have ht := (payoff_prefix (δ := δ) H (Nat.le_succ_of_le hk)).integrable
    have he := avg_le (hu.add hv) ht (fun _ _ => payoff_step)
    rw [avg_add hu hv, H.cancel k _ hw, add_zero] at he
    exact ih.trans he

theorem Fair.maximal (H : Fair X) (hij : i ≤ j) :
    δ * avg (fun x => flag (Hit X i δ j x)) ≤
      avg (fun x => change (X i x) (X j x)) := by
  have hf := (H.hit_prefix (δ := δ) hij).integrable
  have hp := (payoff_prefix (δ := δ) H hij).integrable
  have hc := (((H.adapted i).later hij).pair (H.adapted j) change).integrable
  have he := avg_le ((hf.const_mul δ).add hp) hc (by
    intro x _
    by_cases hh : Hit X i δ j x
    · simp [payoff, flag, hh]
    · simp only [payoff, flag, hh, ↓reduceIte, mul_zero, zero_mul, add_zero, change]
      positivity)
  rw [avg_add (hf.const_mul δ) hp, avg_mul] at he
  exact le_trans (le_add_of_nonneg_right (payoff_nonneg H hij)) he

theorem stopped_maximal (F : ℝ → ℝ) (test : ℕ → ℕ → Bool) (hij : i ≤ j)
    {r : ℝ} (hr : 0 < r) (δ : ℝ) :
    δ * avg (fun x => flag (Hit (T F test) i δ j x)) ≤
      r + (1+r)/r * (V (T F test) j - V (T F test) i) := by
  have H := stopped_slopes_fair F test
  exact (H.maximal hij).trans (H.mean_change hr hij)

#print axioms Fair.maximal
#print axioms stopped_maximal

end Packing
