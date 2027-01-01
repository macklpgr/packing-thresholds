import RadixGaps
import WeightedSchedule
import ModulusExtension
import RadixPacking

noncomputable section
namespace Packing
open Set MeasureTheory

/-- The dyadic modulus in (1), with the harmless extra level zero. -/
def Controlled (Φ : ℕ → ℝ) (F : ℝ → ℝ) : Prop :=
  Continuous F ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x y : ℝ,
    |x-y| ≤ 1 / 2^n → |F x - F y| ≤ C * Φ n / 2^n

theorem RadixPath.extend (r : RadixPath) {Φ : ℕ → ℝ} (hΦ : Monotone Φ)
    (h1 : ∀ n, 1 ≤ Φ n) (hs : Summable (fun n => (r.B n:ℝ) * (1 / Φ n))) :
    ∃ F : ℝ → ℝ, Controlled Φ F ∧ ∃ E ⊆ Ico (0:ℝ) 1, MeasurableSet E ∧
      volume E ≠ 0 ∧ EqOn F r.graph E := by
  have hp (n) := zero_lt_one.trans_le (h1 n)
  obtain ⟨A,ha,E,he,hm,hv,hgap⟩ := r.trim hp hs
  have hne : E.Nonempty := nonempty_of_measure_ne_zero hv
  let L := fun n => A * Φ n
  have hl : Monotone L := fun _ _ h => mul_le_mul_of_nonneg_left (hΦ h) ha.le
  have hpos (n) : 0 < L n := mul_pos ha (hp n)
  have h (x : ℝ) (hx : x ∈ E) (y : ℝ) (hy : y ∈ E) (n : ℕ) :
      r.graph x - r.graph y ≤ 1 / 2^n + L n * |x-y| := by
    have hcase (j : ℕ) : (r.height j x = r.height j y ∧ r.index j x = r.index j y) ∨
        r.graph x - r.graph y ≤ L j * |x-y| := by
      induction j with
      | zero =>
        left
        have hi {z : ℝ} (hz : z ∈ E) : ⌊z⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using he hz)
        simp [height,index,scale,hi hx,hi hy]
      | succ j ih =>
        have hu := mul_le_mul_of_nonneg_right (hl (Nat.le_succ j)) (abs_nonneg (x-y))
        rcases ih with ⟨hh,hi⟩|h
        · by_cases ht : r.index (j+1) x = r.index (j+1) y
          · left; exact ⟨by rw [height,height,hh,step,step,ht,hi],ht⟩
          · right
            apply le_trans _ ((hgap x hx y hy j ht).trans hu)
            linarith only [hh, (r.tail j x).2, (r.tail j y).1]
        · exact Or.inr (h.trans hu)
    rcases hcase n with ⟨hh,_⟩|h
    · apply le_add_of_le_of_nonneg _ (mul_nonneg (hpos n).le (abs_nonneg _))
      apply le_trans _ (one_div_le_one_div_of_le (by positivity) (r.scale_lower n))
      linarith only [hh, (r.tail n x).2, (r.tail n y).1]
    · exact le_add_of_nonneg_of_le (by positivity) h
  obtain ⟨F,hF,heq,hbound⟩ := extend_modulus hne r.graph (fun x => (r.graph_range x).1) hl hpos h
  refine ⟨F,⟨hF, A+1, by positivity, fun n x y hxy => ?_⟩, E,he,hm,hv,heq⟩
  apply (hbound x y n).trans
  have hu := mul_le_mul_of_nonneg_left hxy (hpos n).le
  unfold L at hu ⊢
  apply (add_le_add (div_le_div_of_nonneg_right (h1 n) (by positivity : (0:ℝ) ≤ 2^n)) hu).trans
  exact le_of_eq (by ring)

theorem continuous_integer_upper (T : Finset ℤ) (hne : T.Nonempty) {Φ : ℕ → ℝ}
    (hΦ : Monotone Φ) (h1 : ∀ n, 1 ≤ Φ n) (hs : Summable (fun n => 1 / Φ n)) :
    ∃ F : ℝ → ℝ, Controlled Φ F ∧ ∃ E ⊆ Ico (0:ℝ) 1, MeasurableSet E ∧
      volume E ≠ 0 ∧ ∀ t ∈ T, ∀ c : ℝ,
        packDim ((fun x => c * graphProj F t x) '' E) ≤ finiteExponent (realSlopes T) := by
  obtain ⟨r,hw,hr⟩ := RadixPath.weighted_schedule T hne _ (fun n =>
    one_div_pos.mpr (zero_lt_one.trans_le (h1 n))) hs
  obtain ⟨F,hF,E,he,hm,hv,heq⟩ := r.extend hΦ h1 hw
  refine ⟨F,hF,E,he,hm,hv, fun t ht c =>
    r.dim_le hr (exponent_nonneg _) ht he (c := c) ?_⟩
  intro x hx
  simp only [graphProj, heq hx]

#print axioms continuous_integer_upper
end Packing
