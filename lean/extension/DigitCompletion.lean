import DigitCollisions
import DigitTranslates

/-! Fill an entire radix using translates of the hashed cloud. The two bounded
integers in the encoding account separately for flooring and reduction mod B. -/

noncomputable section
namespace Packing
open Finset Real

def corrections (t : ℤ) := Finset.Icc (-(2*(|t|+2))) (2*(|t|+2))

private lemma floor_loss (u x y : ℝ) (t : ℤ) :
    |⌊u*y⌋ + t*⌊u*x⌋ - ⌊u*(y+t*x)⌋| ≤ |t| + 2 := by
  let z := u*(y+t*x)
  have he : z = u*y + t*(u*x) := by unfold z; ring
  have ht : |(t:ℝ)*(u*x-⌊u*x⌋)| ≤ |(t:ℝ)| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [Int.lt_floor_add_one (u*x)])
  have ha : |(⌊u*y⌋:ℝ) + t*⌊u*x⌋ - ⌊z⌋| ≤ |(t:ℝ)| + 2 := by
    apply abs_le.mpr
    constructor <;> linarith only [he, (abs_le.mp ht).1, (abs_le.mp ht).2,
      Int.floor_le (u*y), Int.lt_floor_add_one (u*y), Int.floor_le z, Int.lt_floor_add_one z]
  exact_mod_cast ha

lemma digit_corrections {B : ℕ} (hb : 0 < B) (u x y : ℝ) (t : ℤ) :
    ∃ e ∈ corrections t, ∃ w ∈ corrections t,
      digit B u y + t * digit B u x = digit B u (y+t*x) + e + w*B := by
  let z := y+t*x
  let e := ⌊u*y⌋ + t*⌊u*x⌋ - ⌊u*z⌋
  let w := ⌊u*z⌋ / (B:ℤ) - ⌊u*y⌋ / (B:ℤ) - t*(⌊u*x⌋ / (B:ℤ))
  have he : |e| ≤ |t|+2 := floor_loss u x y t
  have heq (a : ℝ) : ⌊u*a⌋ = digit B u a + B * (⌊u*a⌋ / (B:ℤ)) :=
    (Int.emod_add_mul_ediv _ _).symm
  have eq : digit B u y + t * digit B u x = digit B u z + e + w*B := by
    have ee : e = (digit B u y + B * (⌊u*y⌋ / (B:ℤ))) +
        t*(digit B u x + B * (⌊u*x⌋ / (B:ℤ))) -
        (digit B u z + B * (⌊u*z⌋ / (B:ℤ))) :=
      congrArg₂ (· - ·) (congrArg₂ (· + ·) (heq y) (congrArg (t * ·) (heq x))) (heq z)
    rw [ee]
    unfold w
    ring
  refine ⟨e, mem_Icc.mpr (abs_le.mp (he.trans (by linarith [abs_nonneg t]))),
    w, mem_Icc.mpr (abs_le.mp ?_), eq⟩
  have hB : (1 : ℤ) ≤ B := by exact_mod_cast hb
  have ht : |t*digit B u x| ≤ |t| * B := by
    rw [abs_mul, abs_of_nonneg (digit_range hb u x).1]
    exact mul_le_mul_of_nonneg_left (digit_range hb u x).2.le (abs_nonneg _)
  have hk := mul_le_mul_of_nonneg_left hB (by positivity : (0:ℤ) ≤ |t|+2)
  obtain ⟨hy₁, hy₂⟩ := digit_range hb u y
  obtain ⟨hz₁, hz₂⟩ := digit_range hb u z
  apply le_of_mul_le_mul_right _ (by omega : (0:ℤ) < B)
  rw [← abs_of_nonneg (by omega : (0:ℤ) ≤ B), ← abs_mul, abs_of_nonneg (by omega : (0:ℤ) ≤ B)]
  apply abs_le.mpr
  constructor <;> linarith only [eq, (abs_le.mp ht).1, (abs_le.mp ht).2,
    (abs_le.mp he).1, (abs_le.mp he).2, hk, hy₁,hy₂,hz₁,hz₂,hB]

/-- Projection counts on the complete digit graph, in integer arithmetic. -/
def digitCount (B : ℕ) (g : ℤ → ℤ) (t : ℤ) :=
  ((alphabet B).image (fun i => g i + t*i)).card

theorem complete_cloud (P : Cloud) {B k : ℕ} (hp : inputs P = B) (hb : 0 < B)
    (hk : 36 * log B < k) :
    ∃ g : ℤ → ℤ, g 0 = 0 ∧ (∀ i ∈ alphabet B, g i ∈ alphabet B) ∧
      ∀ t : ℤ, digitCount B g t ≤ outputs P t * ((corrections t).card^2 * k) + 1 := by
  obtain ⟨u, hu⟩ := dense_digits (P.image Prod.fst) hp hb
  have ha : (P.image Prod.fst).image (digit B u) ⊆ alphabet B := by
    intro i hi
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    exact mem_Ico.mpr (digit_range hb u x)
  obtain ⟨H,hH,hcover⟩ := translate_cover hb ha hu hk
  have hsel : ∀ i : ℤ, ∃ p : ℝ × ℝ, ∃ s : ℤ, i ∈ alphabet B →
      p ∈ P ∧ s ∈ H ∧ i-s = digit B u p.1 := by
    intro i
    by_cases hi : i ∈ alphabet B
    · obtain ⟨s, hs, h⟩ := hcover i hi
      obtain ⟨x, hx, he⟩ := mem_image.mp h
      obtain ⟨p, hp', rfl⟩ := mem_image.mp hx
      exact ⟨p,s,fun _ => ⟨hp', hs, he.symm⟩⟩
    · exact ⟨(0,0),0, by simp [hi]⟩
  choose p s hs using hsel
  let g := fun i : ℤ => if i = 0 then 0 else digit B u (p i).2
  refine ⟨g, by simp [g], ?_, fun t => ?_⟩
  · intro i _
    apply mem_Ico.mpr
    unfold g
    split
    · exact ⟨le_rfl, by exact_mod_cast hb⟩
    · exact digit_range hb u _
  let codes := (P.image (proj t)) ×ˢ ((corrections t ×ˢ corrections t) ×ˢ H)
  let decode := fun a : ℝ × (ℤ × ℤ) × ℤ =>
    digit B u a.1 + a.2.1.1 + a.2.1.2 * B + t * a.2.2
  have hsub : (alphabet B).image (fun i => g i + t*i) ⊆ insert 0 (codes.image decode) := by
    intro a ha'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha'
    by_cases hzero : i = 0
    · simp [hzero, g]
    obtain ⟨hp',hs',he⟩ := hs i hi
    obtain ⟨e, he', w, hw, eq⟩ := digit_corrections hb u (p i).1 (p i).2 t
    apply mem_insert_of_mem
    refine mem_image.mpr ⟨(proj t (p i), (e,w), s i), mem_product.mpr
      ⟨mem_image_of_mem _ hp', mem_product.mpr ⟨mem_product.mpr ⟨he',hw⟩,hs'⟩⟩, ?_⟩
    simp only [decode, proj, g, ite_eq_right hzero]
    rw [← eq, ← he]
    ring
  apply (card_le_card hsub).trans
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply card_image_le.trans
  unfold codes outputs
  rw [card_product, card_product, card_product, sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hH)

#print axioms complete_cloud
end Packing
