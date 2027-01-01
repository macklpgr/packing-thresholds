import DyadicPacking

/-! Ordinary integer translates avoid wraparound. At each step we remove
at least a 1/36 fraction of the remaining digits. -/

noncomputable section
namespace Packing
open Finset Real

def alphabet (B : ℕ) : Finset ℤ := Finset.Ico 0 B

lemma alphabet_card (B : ℕ) : (alphabet B).card = B := by simp [alphabet]

private lemma translate_step {B : ℕ} (hb : 0 < B) {A U : Finset ℤ}
    (ha : A ⊆ alphabet B) (hd : B ≤ 12 * A.card) (hu : U ⊆ alphabet B) :
    ∃ z : ℤ, ∃ V ⊆ U, U.card ≤ 36 * V.card ∧ ∀ x ∈ V, x-z ∈ A := by
  let Z := Finset.Icc (-(B:ℤ)) B
  let f := fun p : ℤ × ℤ => p.1 - p.2
  let fiber := fun z => (U ×ˢ A).filter (fun p => f p = z)
  have hm : ∀ p ∈ U ×ˢ A, f p ∈ Z := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp (hu h₁)
    obtain ⟨h₅,h₆⟩ := mem_Ico.mp (ha h₂)
    apply mem_Icc.mpr
    unfold f
    omega
  have hz : Z.card ≤ 3*B := by unfold Z; rw [Int.card_Icc]; omega
  have hn : Z.Nonempty := ⟨0, mem_Icc.mpr (by omega)⟩
  obtain ⟨z, _, hmax⟩ := Z.exists_max_image (fun z => (fiber z).card) hn
  have he : U.card*A.card ≤ 3*B*(fiber z).card := by
    rw [← card_product, card_eq_sum_card_fiberwise hm]
    apply (sum_le_sum hmax).trans
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hz
  have hc : U.card ≤ 36*(fiber z).card := by
    apply le_of_mul_le_mul_right _ hb
    calc
      _ ≤ U.card * (12*A.card) := Nat.mul_le_mul_left _ hd
      _ = 12*(U.card*A.card) := by ring
      _ ≤ 12*(3*B*(fiber z).card) := Nat.mul_le_mul_left _ he
      _ = _ := by ring
  have hi : Set.InjOn Prod.fst (↑(fiber z) : Set (ℤ × ℤ)) := by
    intro x hx y hy hxy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    unfold f at hx' hy'
    exact Prod.ext hxy (by omega)
  refine ⟨z, (fiber z).image Prod.fst, ?_, by rw [card_image_of_injOn hi]; exact hc, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hp', heq⟩ := mem_filter.mp hp
    unfold f at heq
    rw [show p.1-z = p.2 by omega]
    exact (mem_product.mp hp').2

private lemma translate_iterate {B : ℕ} (hb : 0 < B) {A : Finset ℤ}
    (ha : A ⊆ alphabet B) (hd : B ≤ 12 * A.card) (k : ℕ) {U : Finset ℤ}
    (hu : U ⊆ alphabet B) :
    ∃ H V : Finset ℤ, H.card ≤ k ∧ (V.card : ℝ) ≤ exp (-(k:ℝ)/36) * U.card ∧
      ∀ x ∈ U, x ∈ V ∨ ∃ z ∈ H, x-z ∈ A := by
  induction k generalizing U with
  | zero => exact ⟨∅, U, by simp, by simp, fun _ h => Or.inl h⟩
  | succ k ih =>
    obtain ⟨z, W, hw, hcut, hh⟩ := translate_step hb ha hd hu
    obtain ⟨H,V,hH,hV,hcover⟩ := ih (U := U \ W) (sdiff_subset.trans hu)
    refine ⟨insert z H, V, (card_insert_le ..).trans (Nat.succ_le_succ hH), hV.trans ?_, ?_⟩
    · have he : ((U \ W).card : ℝ) + W.card = U.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hw
      have hc : (U.card : ℝ) ≤ 36 * W.card := by exact_mod_cast hcut
      rw [Nat.cast_succ, show -((k:ℝ)+1)/36 = -k/36 + -1/36 by ring,
        exp_add, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (-1 / 36)) (Nat.cast_nonneg (α := ℝ) U.card)]
    · intro x hx
      by_cases hxw : x ∈ W
      · exact Or.inr ⟨z, mem_insert_self .., hh x hxw⟩
      rcases hcover x (mem_sdiff.mpr ⟨hx, hxw⟩) with h | ⟨s, hs, hh'⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, mem_insert_of_mem hs, hh'⟩

theorem translate_cover {B : ℕ} (hb : 0 < B) {A : Finset ℤ}
    (ha : A ⊆ alphabet B) (hd : B ≤ 12 * A.card) {k : ℕ}
    (hk : 36 * log B < k) :
    ∃ H : Finset ℤ, H.card ≤ k ∧ ∀ x ∈ alphabet B, ∃ z ∈ H, x-z ∈ A := by
  obtain ⟨H,V,hH,hV,hcover⟩ := translate_iterate hb ha hd k (Subset.refl (alphabet B))
  rw [alphabet_card, ← exp_log (by positivity : 0 < (B:ℝ)), ← exp_add] at hV
  have he : (V.card : ℝ) < 1 := hV.trans_lt (exp_lt_one_iff.mpr (by linarith))
  have hem : V = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ (by exact_mod_cast he : V.card < 1)))
  exact ⟨H, hH, fun x hx => (hcover x hx).resolve_left (by simp [hem])⟩

end Packing
