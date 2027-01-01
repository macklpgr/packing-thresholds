import Interpolation

/-! Integrated square functions. No orthogonality or interpolation
hypothesis is required from the caller. -/

noncomputable section
open Set Finset MeasureTheory
namespace Packing

variable {F : ℝ → ℝ} {M : ℕ} {A : ℝ}

def mse (F : ℝ → ℝ) (i : ℕ) := avg (fun x => err F i x ^ 2)

lemma avg_sq_nonneg {f : ℝ → ℝ} (hi : Integrable01 (fun x => f x ^ 2)) :
    0 ≤ avg (fun x => f x ^ 2) := by
  rw [← avg_const 0]
  exact avg_le intervalIntegrable_const hi (fun x _ => sq_nonneg (f x))

lemma avg_sq_le {f : ℝ → ℝ} (hi : Integrable01 (fun x => f x ^ 2))
    (h : ∀ x ∈ Ioo (0:ℝ) 1, |f x| ≤ A) : avg (fun x => f x ^ 2) ≤ A^2 := by
  apply le_trans _ (avg_const (A^2)).le
  apply avg_le hi intervalIntegrable_const
  intro x hx
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2

lemma mse_step (hF : ContinuousOn F (Icc 0 1)) (i : ℕ) :
    2 * mse F i ≤ mse F (i+1) + (energy (S F) (i+1) - energy (S F) i) := by
  have hd := (((slopes_fair F).diff_prefix i).map (· ^ 2)).integrable
  unfold mse
  rw [← (slopes_fair F).energy_step, ← avg_add (error_integrable hF (i+1)) hd, ← avg_mul]
  exact avg_le ((error_integrable hF i).const_mul 2)
    ((error_integrable hF (i+1)).add hd) fun _ hx => err_step F i hx

theorem interpolation_energy (hF : ContinuousOn F (Icc 0 1)) (M : ℕ) :
    (∑ i ∈ range M, mse F i) + mse F 0 + energy (S F) 0 ≤
      mse F M + energy (S F) M := by
  induction M with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ]
    linarith only [ih, mse_step hF i]

theorem square_function (hF : ContinuousOn F (Icc 0 1)) (h : Modulus F M A) :
    ∑ i ∈ range M, avg (fun x => (2^i * (F x - L F i x))^2) ≤ 2 * A^2 := by
  have hm : mse F M ≤ A^2 := avg_sq_le (error_integrable hF M) (fun _ hx => h.error_bound hx)
  have he : energy (S F) M ≤ A^2 :=
    avg_sq_le ((S_prefix F M).map (· ^ 2)).integrable (fun _ hx => h.slope_bound hx)
  have hm0 : 0 ≤ mse F 0 := avg_sq_nonneg (error_integrable hF 0)
  have he0 : 0 ≤ energy (S F) 0 := avg_sq_nonneg ((S_prefix F 0).map (· ^ 2)).integrable
  change ∑ i ∈ range M, mse F i ≤ _
  linarith only [interpolation_energy hF M, hm, he, hm0, he0]

/-- Stopping only deletes increments, even when the terminal cap applies
solely to the original slopes. -/
theorem stopped_square_function (h : Modulus F M A) (test : ℕ → ℕ → Bool) :
    ∑ i ∈ range M, avg (fun x => (T F test (i+1) x - T F test i x)^2) ≤ A^2 := by
  calc
    _ ≤ ∑ i ∈ range M, avg (fun x => (S F (i+1) x - S F i x)^2) := by
      apply sum_le_sum
      intro i _
      apply avg_le ((((stopped_slopes_fair F test).diff_prefix i).map (· ^ 2)).integrable)
        ((((slopes_fair F).diff_prefix i).map (· ^ 2)).integrable)
      intro x _
      unfold T
      rw [stopped, add_sub_cancel_left]
      split
      · exact le_rfl
      · rw [zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
    _ = energy (S F) M - energy (S F) 0 := (slopes_fair F).square_function M
    _ ≤ _ := sub_le_self _ (avg_sq_nonneg ((S_prefix F 0).map (· ^ 2)).integrable) |>.trans
      (avg_sq_le ((S_prefix F M).map (· ^ 2)).integrable (fun _ hx => h.slope_bound hx))

#print axioms interpolation_energy
#print axioms square_function
#print axioms stopped_square_function

end Packing
