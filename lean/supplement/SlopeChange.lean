import Martingale
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The normalized slope-change estimate in Section 2. -/

noncomputable section
namespace Packing

def phi (x : ℝ) : ℝ := |x| - Real.log (1 + |x|)
def change (x y : ℝ) : ℝ := |y-x| / (1 + |x|)

/-- The first term of the odd-power expansion of the logarithm. -/
private lemma log_ratio {p q : ℝ} (hq : 0 < q) (hp : q ≤ p) :
    2 * ((p-q) / (p+q)) ≤ Real.log (p/q) := by
  have hpq : 0 < p+q := by linarith
  let z := (p-q) / (p+q)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hp) hpq.le
  have ht : z < 1 := (div_lt_iff₀ hpq).mpr (by linarith)
  have he : (1+z) / (1-z) = p/q := by
    apply (div_eq_iff (by linarith : 1-z ≠ 0)).mpr
    unfold z
    field_simp
    ring
  have hl := Real.sum_range_le_log_div hz ht 1
  rw [he] at hl
  simp at hl
  change 2 * z ≤ _
  linarith

/-- Two triangle inequalities and the identity 2x(y-x) = y²-x²-(y-x)²
allow the same comparison on both sides of zero. -/
private lemma remainder {a b d v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ht : b ≤ a+d) (hs : a ≤ b+d) (hv : 2*v = b^2-a^2-d^2) :
    a-b + (v+d)/(1+a) ≤ Real.log ((1+a+d)/(1+b)) := by
  have hp : 0 < 1+a := by positivity
  have hq : 0 < 2+a+b+d := by positivity
  have hmul := mul_nonneg (sub_nonneg.mpr ht)
    (sub_nonneg.mpr (pow_le_pow_left₀ ha hs 2))
  calc
    _ = (a+d-b)*(2+a-b-d)/(2*(1+a)) := by
      field_simp
      linarith only [hv]
    _ ≤ 2*((1+a+d-(1+b))/(1+a+d+(1+b))) := by
      rw [show 1+a+d+(1+b) = 2+a+b+d by ring, ← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) hq).mpr
      linarith only [hmul]
    _ ≤ _ := log_ratio (by positivity) (by linarith)

/-- Pointwise lower bound for the error in the tangent approximation. -/
theorem phi_tangent (x y : ℝ) :
    phi (change x y) ≤ phi y - phi x - x/(1+|x|) * (y-x) := by
  have hp : 0 < 1+|x| := by positivity
  have ht : |y| ≤ |x| + |y-x| := by linarith [abs_sub_abs_le_abs_sub y x]
  have hs : |x| ≤ |y| + |y-x| := by
    have h := abs_sub_abs_le_abs_sub x y
    rw [abs_sub_comm] at h
    linarith
  have hv : 2*(x*(y-x)) = |y|^2 - |x|^2 - |y-x|^2 := by
    rw [sq_abs, sq_abs, sq_abs]
    ring
  have hl := remainder (abs_nonneg x) (abs_nonneg y) (abs_nonneg (y-x)) ht hs hv
  rw [Real.log_div (by positivity) (by positivity), add_div, mul_div_right_comm] at hl
  unfold phi change
  rw [abs_of_nonneg (by positivity : 0 ≤ |y-x| / (1+|x|)),
    show 1+|y-x|/(1+|x|) = (1+|x|+|y-x|)/(1+|x|) by field_simp,
    Real.log_div (by positivity) (by positivity)]
  linarith only [hl]

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  unfold phi
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+|x|)]

def V (X : ℕ → ℝ → ℝ) (i : ℕ) := avg (fun x => phi (X i x))

variable {X : ℕ → ℝ → ℝ} {i j : ℕ}

theorem Fair.change_bound (H : Fair X) (hij : i ≤ j) :
    avg (fun x => phi (change (X i x) (X j x))) ≤ V X j - V X i := by
  have hi := H.adapted i
  have hj := H.adapted j
  have hl := hi.later hij
  have hw := hi.map (fun x => x / (1+|x|))
  have h1 := (hj.map phi).integrable
  have h2 := (hi.map phi).integrable
  have h3 := ((hw.later hij).pair (hj.pair hl (· - ·)) (· * ·)).integrable
  have h := avg_le (((hl.pair hj change).map phi).integrable) ((h1.sub h2).sub h3)
    (fun x _ => phi_tangent (X i x) (X j x))
  rw [avg_sub (h1.sub h2) h3, avg_sub h1 h2, H.cancel_block hij hw, sub_zero] at h
  exact h

theorem Fair.potential_mono (H : Fair X) : Monotone (V X) := by
  intro i j hij
  have hi := ((((H.adapted i).later hij).pair (H.adapted j) change).map phi).integrable
  have h := avg_le (intervalIntegrable_const (c := (0:ℝ))) hi (fun _ _ => phi_nonneg _)
  rw [avg_const] at h
  exact sub_nonneg.mp (h.trans (H.change_bound hij))

theorem stopped_change (F : ℝ → ℝ) (test : ℕ → ℕ → Bool) (hij : i ≤ j) :
    avg (fun x => phi (change (T F test i x) (T F test j x))) ≤
      V (T F test) j - V (T F test) i :=
  (stopped_slopes_fair F test).change_bound hij

#print axioms phi_tangent
#print axioms stopped_change
#print axioms Fair.potential_mono

end Packing
