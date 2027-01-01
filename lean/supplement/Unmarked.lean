import Variation

/-! Case II of Section 3, from an unmarked start to the finite
geometrically weighted error estimate. -/

noncomputable section
open Finset Set
namespace Packing

variable {F : ℝ → ℝ} {x δ A : ℝ} {n l : ℕ}

lemma change_mul (s t : ℝ) : (1+|s|) * change s t = |t-s| := by
  unfold change
  field_simp

lemma slope_growth (X : ℕ → ℝ → ℝ) (x : ℝ) (n k : ℕ) :
    1 + |X (n+k) x| ≤ (1 + |X n x|) * Real.exp (total (R X x) n k) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    unfold total at *
    rw [sum_range_succ, Real.exp_add, ← mul_assoc, ← Nat.add_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (R X x (n+k)))
      (by positivity : 0 ≤ 1 + |X (n+k) x|)
    rw [mul_add, R, change_mul, mul_one] at h
    unfold R
    linarith only [h, abs_sub_abs_le_abs_sub (X (n+k+1) x) (X (n+k) x)]

lemma unmarked_increment (X : ℕ → ℝ → ℝ)
    (hu : ¬ Marked (R X x) δ n l) {k : ℕ} (hk : k < l) :
    |X (n+k+1) x - X (n+k) x| ≤
      (1+|X n x|) * (Real.exp (k*δ) * ((k+1:ℝ)*δ)) := by
  have ht (i : ℕ) (hi : i ≤ l) : total (R X x) n i ≤ i*δ :=
    le_of_not_gt (fun h => hu ⟨i, hi, h⟩)
  have hc := ht (k+1) hk
  unfold total at hc
  rw [sum_range_succ, Nat.cast_succ] at hc
  have hn : 0 ≤ ∑ j ∈ range k, R X x (n+j) :=
    sum_nonneg (fun _ _ => by unfold R change; positivity)
  have h1 := (slope_growth X x n k).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ht k hk.le)) (by positivity))
  rw [← change_mul, ← mul_assoc]
  exact mul_le_mul h1 (show R X x (n+k) ≤ (k+1:ℝ)*δ by linarith only [hc, hn])
    (by unfold change; positivity) (by positivity)

private lemma err_shift (F : ℝ → ℝ) (n : ℕ) (hx : x ∈ Ioo (0:ℝ) 1) :
    2 * |err F n x| ≤ |S F (n+1) x - S F n x| + |err F (n+1) x| := by
  have h := interpolation_step F n hx
  rw [← abs_of_pos (by positivity : 0 < (2:ℝ)^(n+1)), ← abs_mul,
    show (2:ℝ)^(n+1) * (L F (n+1) x - L F n x) =
      2 * err F n x - err F (n+1) x by unfold err; ring] at h
  have ht := abs_sub_abs_le_abs_sub (2 * err F n x) (err F (n+1) x)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  linarith only [ht, h]

/-- At an unmarked start on a surviving path the error has a small
relative part and a terminal remainder. Here l = N - n. -/
theorem unmarked_error (hx : x ∈ Ioo (0:ℝ) 1) (h : Modulus F (n+l) A)
    (hu : ¬ Marked (R (S F) x) δ n l) :
    |err F n x| ≤ (1+|S F n x|) *
      (∑ k ∈ range l, Real.exp (k*δ) * ((k+1:ℝ)*δ) / 2^(k+1)) + A / 2^l := by
  have hb (j : ℕ) (hj : j ≤ l) :
      |err F n x| ≤ (1+|S F n x|) *
        (∑ k ∈ range j, Real.exp (k*δ) * ((k+1:ℝ)*δ) / 2^(k+1)) +
        |err F (n+j) x| / 2^j := by
    induction j with
    | zero => simp
    | succ k ih =>
      apply le_trans (ih (by omega))
      rw [sum_range_succ, mul_add, add_assoc, ← Nat.add_assoc, ← mul_div_assoc,
        ← add_div, pow_succ]
      apply add_le_add_right
      have hh := err_shift F (n+k) hx
      have hs := unmarked_increment (S F) hu (k := k) hj
      field_simp
      linarith only [hh, hs]
  exact (hb l le_rfl).trans (add_le_add_right
    (div_le_div_of_nonneg_right (h.error_bound hx) (by positivity)) _)

#print axioms slope_growth
#print axioms unmarked_error

lemma live_earlier {test : ℕ → ℕ → Bool} {i j : ℕ} (h : Live test j x) (hij : i ≤ j) :
    Live test i x := by
  induction hij with
  | refl => exact h
  | step _ ih => exact ih (live_prev h)

theorem live_unmarked_error (hx : x ∈ Ioo (0:ℝ) 1) (h : Modulus F (n+l) A)
    {test : ℕ → ℕ → Bool} (hl : Live test (n+l) x)
    (hu : ¬ Marked (R (T F test) x) δ n l) :
    |err F n x| ≤ (1+|S F n x|) *
      (∑ k ∈ range l, Real.exp (k*δ) * ((k+1:ℝ)*δ) / 2^(k+1)) + A / 2^l := by
  apply unmarked_error hx h
  rintro ⟨k, hk, hs⟩
  apply hu
  refine ⟨k, hk, ?_⟩
  have he : total (R (T F test) x) n k = total (R (S F) x) n k := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    unfold R
    rw [T_live F test (n+i) x (live_earlier hl (by omega)),
        T_live F test (n+i+1) x (live_earlier hl (by omega))]
  rwa [he]

#print axioms live_unmarked_error

end Packing
