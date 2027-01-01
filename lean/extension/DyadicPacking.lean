import Dyadic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Packing dimension on the line via countable covers and dyadic upper box growth. -/

noncomputable section
namespace Packing
open MeasureTheory Set Real

/-- Signed bin index, so negative projections are allowed. -/
def bin (n : ℕ) (x : ℝ) : ℤ := ⌊2 ^ n * x⌋

def rate (n : ℕ) : ℝ := n * log 2

lemma rate_nonneg (n : ℕ) : 0 ≤ rate n :=
  mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))

lemma exp_rate (n : ℕ) : exp (rate n) = 2^n := by
  rw [rate, exp_natCast_mul, exp_log (by norm_num : (0:ℝ) < 2)]

/-- Finite lists may include spare bins. The constant is uniform in the scale. -/
def BoxBound (A : Set ℝ) (b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ I : Finset ℤ,
    (∀ x ∈ A, bin n x ∈ I) ∧ (I.card : ℝ) ≤ C * exp (b * rate n)

def coverRates (A : Set ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ U : ℕ → Set ℝ, A ⊆ ⋃ j, U j ∧ ∀ j, BoxBound (U j) b}

/-- Modified upper box dimension, the countable-cover definition used in §1. -/
def packDim (A : Set ℝ) : ℝ := sInf (coverRates A)

lemma BoxBound.mono {A B : Set ℝ} {b c : ℝ} (h : BoxBound B b)
    (hAB : A ⊆ B) (hbc : b ≤ c) : BoxBound A c := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun n => ?_⟩
  obtain ⟨I, hI, hi⟩ := h n
  exact ⟨I, fun x hx => hI x (hAB hx), hi.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hbc (rate_nonneg n))) hC.le)⟩

lemma interval_box (k : ℕ) : BoxBound (Icc (-(k : ℝ)) k) 1 := by
  refine ⟨2*k+1, by positivity, fun n => ?_⟩
  let a : ℤ := 2^n*k
  refine ⟨Finset.Icc (-a) a, ?_, ?_⟩
  · intro x hx
    have ha : (a : ℝ) = 2^n*k := by simp [a]
    have hp : (0:ℝ) < 2^n := by positivity
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      rw [Int.cast_neg, ha, ← mul_neg]
      exact mul_le_mul_of_nonneg_left hx.1 hp.le
    · apply Int.lt_add_one_iff.mp
      apply Int.floor_lt.mpr
      push_cast
      rw [ha]
      linarith [mul_le_mul_of_nonneg_left hx.2 hp.le]
  · have ha : 0 ≤ a := by unfold a; positivity
    rw [Int.card_Icc, one_mul, exp_rate, ← Int.cast_natCast (R := ℝ),
      Int.toNat_of_nonneg (by omega)]
    unfold a
    push_cast
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]

lemma ambient_cover (A : Set ℝ) : 1 ∈ coverRates A := by
  refine ⟨zero_le_one, fun k => Icc (-(k : ℝ)) k, ?_, interval_box⟩
  intro x _
  obtain ⟨k, hk⟩ := exists_nat_gt |x|
  exact mem_iUnion.mpr ⟨k, abs_le.mp hk.le⟩

lemma packDim_bounds (A : Set ℝ) : packDim A ∈ Icc (0:ℝ) 1 :=
  ⟨le_csInf ⟨1, ambient_cover A⟩ (fun _ h => h.1),
    csInf_le ⟨0, fun _ h => h.1⟩ (ambient_cover A)⟩

lemma packDim_cover {A : Set ℝ} {b : ℝ} (h : packDim A < b) :
    b ∈ coverRates A := by
  obtain ⟨c, ⟨hc, U, hu, hU⟩, hcb⟩ := exists_lt_of_csInf_lt
    (show (coverRates A).Nonempty from ⟨1, ambient_cover A⟩) h
  exact ⟨hc.trans hcb.le, U, hu, fun j => (hU j).mono Subset.rfl hcb.le⟩

/-- Outer measure suffices, even for arbitrary projection preimages. -/
lemma positive_piece {E : Set ℝ} (hE : volume E ≠ 0) {p : ℝ → ℝ}
    {b : ℝ} (h : packDim (p '' E) < b) :
    ∃ A ⊆ E, volume A ≠ 0 ∧ BoxBound (p '' A) b := by
  obtain ⟨_, U, hU, hbox⟩ := packDim_cover h
  let A := fun j => E ∩ p ⁻¹' U j
  have hA : E ⊆ ⋃ j, A j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hU (mem_image_of_mem p hx))
    exact mem_iUnion.mpr ⟨j, hx, hj⟩
  have hex : ∃ j, volume (A j) ≠ 0 := by
    by_contra! hall
    exact hE (measure_mono_null hA (measure_iUnion_null hall))
  obtain ⟨j, hj⟩ := hex
  refine ⟨A j, inter_subset_left, hj, (hbox j).mono ?_ le_rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hx.2

/-- Pull back finitely many independent covers, retaining positive outer measure. -/
theorem common_piece {ι : Type*} (T : Finset ι) (p : ι → ℝ → ℝ)
    (b : ι → ℝ) {E : Set ℝ} (hE : volume E ≠ 0)
    (h : ∀ t ∈ T, packDim (p t '' E) < b t) :
    ∃ A ⊆ E, volume A ≠ 0 ∧ ∀ t ∈ T, BoxBound (p t '' A) (b t) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨E, Subset.rfl, hE, by simp⟩
  | @insert t T _ ih =>
    obtain ⟨B, hBE, hB, hb⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨c, hc, hc'⟩ := exists_between (h t (Finset.mem_insert_self ..))
    have hd : packDim (p t '' B) ≤ c := by
      obtain ⟨h0, U, hu, hU⟩ := packDim_cover hc
      exact csInf_le ⟨0, fun _ hi => hi.1⟩
        ⟨h0, U, (image_mono hBE).trans hu, hU⟩
    obtain ⟨A, hAB, hA, ha⟩ := positive_piece hB (hd.trans_lt hc')
    refine ⟨A, hAB.trans hBE, hA, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha
    · exact (hb i hi).mono (image_mono hAB) le_rfl

/-- Exact mesh lower bound for every finite covering list of occupied input bins. -/
theorem input_count {A : Set ℝ} {n : ℕ} {I : Finset ℤ}
    (h : ∀ x ∈ A, bin n x ∈ I) :
    volume.real A * 2^n ≤ (I.card : ℝ) := by
  let cell := fun i : ℤ => Ico ((i : ℝ) / 2^n) ((i+1 : ℝ) / 2^n)
  have hp : (0:ℝ) < 2^n := by positivity
  have hs : A ⊆ ⋃ i ∈ I, cell i := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨_, h x hx, ?_, ?_⟩
    · rw [div_le_iff₀ hp, mul_comm]
      exact Int.floor_le _
    · rw [lt_div_iff₀ hp, mul_comm]
      exact Int.lt_floor_add_one _
  have hf : volume (⋃ i ∈ I, cell i) ≠ ⊤ := by
    refine ne_of_lt ((measure_biUnion_finset_le I cell).trans_lt ?_)
    exact ENNReal.sum_lt_top.mpr fun i _ => by simp [cell, Real.volume_Ico]
  apply (le_div_iff₀ hp).mp
  apply (measureReal_mono hs hf).trans
  apply (measureReal_biUnion_finset_le I cell).trans
  simp only [cell, Real.volume_real_Ico, ← sub_div, add_sub_cancel_left,
    max_eq_left (by positivity : (0:ℝ) ≤ 1 / 2^n), Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

end Packing
