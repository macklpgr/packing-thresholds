import SquareFunction

/-! Section 4, counting failures of the absolute interpolation tolerance. -/

noncomputable section
open Set MeasureTheory Finset
namespace Packing

def uniform : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

instance : IsFiniteMeasure uniform := by
  unfold uniform
  infer_instance

/-- An event B can be any set. For measurable B of positive probability
this sum of conditional probabilities is the expected number of bad starts. -/
def badStarts (F : ℝ → ℝ) (M : ℕ) (B : Set ℝ) (u : ℝ) :=
  ∑ i ∈ range M, uniform.real (B ∩ {x | u < |err F i x|}) / uniform.real B

theorem bad_starts_bound {F : ℝ → ℝ} {M : ℕ} {B : Set ℝ} {u A : ℝ}
    (hF : ContinuousOn F (Icc 0 1)) (h : Modulus F M A)
    (hB : 0 < uniform.real B) (hu : 0 < u) :
    badStarts F M B u ≤ 2 * A^2 / (u^2 * uniform.real B) := by
  apply (le_div_iff₀ (by positivity)).mpr
  unfold badStarts
  rw [sum_mul]
  apply le_trans _ (square_function hF h)
  apply sum_le_sum
  intro i _
  have hi : Integrable (fun x => err F i x ^ 2) uniform := (error_integrable hF i).1
  have hn : 0 ≤ᵐ[uniform] (fun x => err F i x ^ 2) :=
    Filter.Eventually.of_forall fun x => sq_nonneg _
  have hmk := mul_meas_ge_le_integral_of_nonneg hn hi (u^2)
  change _ ≤ avg (fun x => err F i x ^ 2)
  unfold avg
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply le_trans _ hmk
  rw [mul_comm (u^2), ← mul_assoc, div_mul_cancel₀ _ hB.ne', mul_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  have hx' : u < |err F i x| := hx.2
  change u^2 ≤ err F i x ^ 2
  simpa only [sq_abs] using pow_le_pow_left₀ hu.le hx'.le 2

#print axioms bad_starts_bound

end Packing
