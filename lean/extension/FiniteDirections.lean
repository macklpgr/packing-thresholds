import DyadicPacking

/-! The finite projection constant and simultaneous dyadic discretization (§1). -/

noncomputable section
open Set MeasureTheory Real
namespace Packing

abbrev Cloud := Finset (ℝ × ℝ)

def proj (t : ℝ) (z : ℝ × ℝ) := z.2 + t * z.1
def graphProj (F : ℝ → ℝ) (t x : ℝ) := F x + t * x
def inputs (P : Cloud) := (P.image Prod.fst).card
def outputs (P : Cloud) (t : ℝ) := (P.image (proj t)).card

def ratios (T : Finset ℝ) : Set ℝ :=
  {a | ∃ P : Cloud, 1 < inputs P ∧
    a = log (↑(T.sup (outputs P)) : ℝ) / log (inputs P)}

def finiteExponent (T : Finset ℝ) : ℝ := sInf (ratios T)

lemma exponent_le (T : Finset ℝ) {P : Cloud} (hP : 1 < inputs P) :
    finiteExponent T ≤ log (↑(T.sup (outputs P)) : ℝ) / log (inputs P) := by
  refine csInf_le ?_ ⟨P, hP, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨Q, _, rfl⟩
  exact div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)

lemma outputs_pos {P : Cloud} (h : 1 < inputs P) (t : ℝ) : 0 < outputs P t := by
  have hp : 0 < P.card := lt_of_lt_of_le (lt_trans Nat.zero_lt_one h) Finset.card_image_le
  exact Finset.card_pos.mpr ((Finset.card_pos.mp hp).image _)

/-- A rational slope allows a fixed finite error alphabet at every precision. -/
theorem rounding_alphabet (r : ℚ) :
    ∃ J : Finset ℝ, ∀ x y : ℝ,
      (⌊y⌋ : ℝ) + (r : ℝ) * ⌊x⌋ - ⌊y + (r : ℝ) * x⌋ ∈ J := by
  let q : ℤ := r.den
  let p : ℤ := r.num
  have hq : 0 < (q : ℝ) := by unfold q; exact_mod_cast r.den_pos
  have hr : (q : ℝ) * (r : ℝ) = p := by
    rw [Rat.cast_def]
    simp only [q, p, Int.cast_natCast]
    exact mul_div_cancel₀ _ (by exact_mod_cast r.den_pos.ne')
  let K := q + |p|
  refine ⟨(Finset.Icc (-K) K).image (fun z : ℤ => (z : ℝ) / q), fun x y => ?_⟩
  let z := y + (r : ℝ) * x
  let e := q * ⌊y⌋ + p * ⌊x⌋ - q * ⌊z⌋
  have he : (e : ℝ) = q * ((⌊y⌋ : ℝ) + r * ⌊x⌋ - ⌊z⌋) := by
    unfold e
    push_cast
    rw [← hr]
    ring
  refine Finset.mem_image.mpr ⟨e, Finset.mem_Icc.mpr ?_, (div_eq_iff hq.ne').mpr
    (he.trans (mul_comm ..))⟩
  have hb : |(p : ℝ) * (x - ⌊x⌋)| ≤ |(p : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [Int.lt_floor_add_one x])
  have hz : q * z = (q : ℝ) * y + (p : ℝ) * x := by
    unfold z
    rw [mul_add, ← mul_assoc, hr]
  have h₁ := mul_le_mul_of_nonneg_left (Int.floor_le y) hq.le
  have h₂ := mul_lt_mul_of_pos_left (Int.lt_floor_add_one y) hq
  have h₃ := mul_le_mul_of_nonneg_left (Int.floor_le z) hq.le
  have h₄ := mul_lt_mul_of_pos_left (Int.lt_floor_add_one z) hq
  have bounds : -(K : ℝ) ≤ e ∧ (e : ℝ) ≤ K := by
    unfold K e
    push_cast
    constructor <;> linarith only [h₁, h₂, h₃, h₄, hz, (abs_le.mp hb).1, (abs_le.mp hb).2]
  exact_mod_cast bounds

def rounded (F : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ × ℝ :=
  (bin n x, bin n (F x))

lemma rounded_count {F : ℝ → ℝ} {A : Set ℝ} {t b : ℝ}
    (ht : ∃ r : ℚ, (r : ℝ) = t) (h : BoxBound (graphProj F t '' A) b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (P : Cloud), (↑P : Set (ℝ × ℝ)) ⊆ rounded F n '' A →
      (outputs P t : ℝ) ≤ C * exp (b * rate n) := by
  obtain ⟨r, rfl⟩ := ht
  obtain ⟨J, hJ⟩ := rounding_alphabet r
  obtain ⟨C, hC, h⟩ := h
  have hj : 0 < J.card := Finset.card_pos.mpr ⟨_, hJ 0 0⟩
  refine ⟨C * J.card, by positivity, fun n P hP => ?_⟩
  obtain ⟨I, hi, hI⟩ := h n
  let f : ℤ × ℝ → ℝ := fun w => w.1 + w.2
  have hsub : P.image (proj r) ⊆ (I ×ˢ J).image f := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x, hx, rfl⟩ := hP hw
    let a := bin n (graphProj F r x)
    refine Finset.mem_image.mpr ⟨(a, proj r (rounded F n x) - a),
      Finset.mem_product.mpr ⟨hi _ (mem_image_of_mem _ hx), ?_⟩, by simp [f]⟩
    have he := hJ (2^n*x) (2^n*F x)
    rw [show 2^n*F x + (r : ℝ)*(2^n*x) = 2^n * graphProj F r x by unfold graphProj; ring] at he
    exact he
  have hcard : outputs P r ≤ I.card * J.card :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_product I J).le)
  calc
    _ ≤ (I.card : ℝ) * J.card := by exact_mod_cast hcard
    _ ≤ C * exp (b * rate n) * J.card := mul_le_mul_of_nonneg_right hI (by positivity)
    _ = _ := by ring

/-- A sample of the rounded graph realizing every occupied input bin. -/
theorem dyadic_sample (F : ℝ → ℝ) {A : Set ℝ} (ha : A ⊆ Icc (0:ℝ) 1) (n : ℕ) :
    ∃ P : Cloud, (↑P : Set (ℝ × ℝ)) ⊆ rounded F n '' A ∧
      volume.real A * 2^n ≤ (inputs P : ℝ) := by
  obtain ⟨_, _, hb⟩ := interval_box 1
  obtain ⟨I, hi, _⟩ := hb n
  have hf : (bin n '' A).Finite := by
    apply I.finite_toSet.subset
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hx₁, hx₂⟩ := ha hx
    exact hi x (by simp only [mem_Icc, Nat.cast_one]; constructor <;> linarith)
  obtain ⟨B, hB, hfB, he⟩ := hf.exists_subset_finite_image_eq
    (show bin n '' A ⊆ bin n '' A from Subset.rfl)
  let P := hfB.toFinset.image (rounded F n)
  refine ⟨P, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact mem_image_of_mem _ (hB (hfB.mem_toFinset.mp hx))
  · have hI : ∀ x ∈ A, bin n x ∈ hfB.toFinset.image (bin n) := by
      intro x hx
      simpa [← he] using (show bin n x ∈ bin n '' A from mem_image_of_mem _ hx)
    have heq : inputs P = (hfB.toFinset.image (bin n)).card := by
      unfold inputs P
      rw [Finset.image_image]
      have hj := Finset.card_image_of_injective (hfB.toFinset.image (bin n))
        (Int.cast_injective (α := ℝ))
      rw [Finset.image_image] at hj
      exact hj
    rw [heq]
    exact input_count hI

end Packing
