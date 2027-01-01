import RadixGraph

noncomputable section
namespace Packing.RadixPath
open MeasureTheory Set

variable (r : RadixPath)

private def strip (P a : ℝ) :=
  ⋃ i ∈ Finset.range (⌊P⌋₊+1), Ico ((i:ℝ)/P) ((i:ℝ)/P+a)

private lemma strip_size {P a : ℝ} (hp : 1 ≤ P) (ha : 0 < a) :
    volume (strip P a) ≤ ENNReal.ofReal (2 * P * a) := by
  unfold strip
  apply (measure_biUnion_finset_le ..).trans
  simp only [Real.volume_Ico, add_sub_cancel_left]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => ha.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le (by linarith : 0 ≤ P)]) ha.le

private lemma strip_dist {P a x y : ℝ} (hp : 0 < P) (hy : y ∈ Ico (0:ℝ) 1)
    (hx : ⌊P*x⌋ < ⌊P*y⌋) (h : y ∉ strip P a) : a ≤ |x-y| := by
  have hy' := mul_nonneg hp.le hy.1
  have he : (⌊P*y⌋₊ : ℝ) = ⌊P*y⌋ := by
    rw [← Int.cast_natCast, Int.natCast_floor_eq_floor hy']
  have hl : (⌊P*y⌋₊ : ℝ)/P ≤ y := by
    rw [div_le_iff₀ hp, he, mul_comm]; exact Int.floor_le _
  have hr : x < (⌊P*y⌋₊ : ℝ)/P := by
    rw [lt_div_iff₀ hp, he, mul_comm]; exact Int.floor_lt.mp hx
  by_contra! hh
  apply h
  exact mem_iUnion₂.mpr ⟨⌊P*y⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (mul_le_of_le_one_right hp.le hy.2.le))), hl,
    by linarith [(abs_lt.mp hh).1]⟩

theorem trim {Φ : ℕ → ℝ} (hp : ∀ n, 0 < Φ n)
    (hs : Summable (fun n => (r.B n:ℝ) * (1 / Φ n))) :
    ∃ A : ℝ, 0 < A ∧ ∃ E ⊆ Ico (0:ℝ) 1, MeasurableSet E ∧ volume E ≠ 0 ∧
      ∀ x ∈ E, ∀ y ∈ E, ∀ j : ℕ, r.index (j+1) x ≠ r.index (j+1) y →
        1 / r.scale j ≤ A * Φ j * |x-y| := by
  let f := fun n => (r.B n:ℝ) * (1 / Φ n)
  have hf (n) : 0 ≤ f n := mul_nonneg (Nat.cast_nonneg _) (by exact one_div_nonneg.mpr (hp n).le)
  let A := 2 * (∑' n, f n) + 1
  have ha : 0 < A := by unfold A; linarith [show 0 ≤ ∑' n, f n from tsum_nonneg hf]
  let w := fun j => 1 / r.scale j / (A * Φ j)
  have hw (j) : 0 < w j := div_pos (one_div_pos.mpr (r.scale_pos _)) (mul_pos ha (hp _))
  let U := fun j => strip (r.scale (j+1)) (w j)
  have hsize (j : ℕ) : volume (U j) ≤ ENNReal.ofReal ((2/A)*f j) := by
    have h1 : 1 ≤ r.scale (j+1) := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (r.scale_lower _)
    apply (strip_size h1 (hw j)).trans
    apply ENNReal.ofReal_le_ofReal
    unfold w f
    rw [scale]
    have hsj := r.scale_pos j
    have hj := hp j
    exact le_of_eq (by field_simp)
  have hu : volume (⋃ j, U j) < 1 := by
    apply (measure_iUnion_le U).trans_lt
    apply (tsum_le_tsum (f := fun j => volume (U j)) (g := fun j => ENNReal.ofReal ((2/A)*f j)) hsize).trans_lt
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) (hf n))
      (hs.mul_left (2/A)), ENNReal.ofReal_lt_one, tsum_mul_left, div_mul_eq_mul_div,
      div_lt_iff₀ ha]
    change 2 * (∑' n, f n) < 1*A
    unfold A
    linarith
  let E := Ico (0:ℝ) 1 \ ⋃ j, U j
  refine ⟨A,ha,E,sdiff_subset,measurableSet_Ico.diff (MeasurableSet.iUnion
    (fun j => MeasurableSet.biUnion (Set.to_countable _) (fun _ _ => measurableSet_Ico))),
    ?_, ?_⟩
  · intro h
    have hsub : Ico (0:ℝ) 1 ⊆ E ∪ ⋃ j, U j := by
      intro x hx
      by_cases hmem : x ∈ ⋃ j, U j
      · exact Or.inr hmem
      · exact Or.inl ⟨hx,hmem⟩
    have hle := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
    rw [h,zero_add] at hle
    exact hu.not_ge (by simpa using hle)
  intro x hx y hy j hne
  rw [mul_comm (A * Φ j)]
  apply (div_le_iff₀ (mul_pos ha (hp _))).mp
  rcases lt_or_gt_of_ne hne with h|h
  · exact strip_dist (r.scale_pos _) hy.1 h (fun ht => hy.2 (mem_iUnion.mpr ⟨j,ht⟩))
  · rw [abs_sub_comm]
    exact strip_dist (r.scale_pos _) hx.1 h (fun ht => hx.2 (mem_iUnion.mpr ⟨j,ht⟩))

end Packing.RadixPath
