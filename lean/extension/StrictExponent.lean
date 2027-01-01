import DirectionProducts
import ProjectionLower

/-! An integral choice of the product weights from §1. -/

noncomputable section
namespace Packing
open Finset Real

private lemma triple_ordered (b c e : ℝ) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (hm : e - b ≠ -(e - c)) :
    ∃ P : Cloud, inputs P = 256 ∧ (∀ t ∈ ({b,c,e} : Finset ℝ), outputs P t ≤ 32) ∧
      ∀ t, outputs P t ≤ 256 := by
  obtain ⟨A, ha, hb, hc, he, hall⟩ := parallelogram_cloud b c e hbc hbe hce hm
  obtain ⟨B, hB, hBe, hBall⟩ := line_cloud e
  obtain ⟨X, hx, hX⟩ := cloud_power A 3
  obtain ⟨Y, hy, hY⟩ := cloud_power B 2
  obtain ⟨P, hp, hP⟩ := product_cloud X Y
  have bound (t : ℝ) {u v : ℕ} (hu : outputs A t ≤ u) (hv : outputs B t ≤ v) :
      outputs P t ≤ u^3 * v^2 :=
    (hP t).trans (Nat.mul_le_mul ((hX t).trans (Nat.pow_le_pow_left hu _))
      ((hY t).trans (Nat.pow_le_pow_left hv _)))
  refine ⟨P, by rw [hp, hx, hy, ha, hB]; decide, ?_, fun t => bound t (hall t) (hBall t)⟩
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact bound _ hb (hBall _)
  · exact bound _ hc (hBall _)
  · exact (bound _ he hBe).trans (by decide)

theorem triple_cloud (S : Finset ℝ) (hs : S.card = 3) :
    ∃ P : Cloud, inputs P = 256 ∧ (∀ t ∈ S, outputs P t ≤ 32) ∧
      ∀ t, outputs P t ≤ 256 := by
  obtain ⟨b,c,e,hbc,hbe,hce,rfl⟩ := card_eq_three.mp hs
  by_cases hm : e - b = -(e - c)
  · rw [show ({b,c,e} : Finset ℝ) = {b,e,c} by ext; simp; tauto]
    exact triple_ordered b e c hbe hbc hce.symm (fun h => hce (by linarith))
  · exact triple_ordered b c e hbc hbe hce hm

private lemma extend_triple (S : Finset ℝ) (hs : S.card = 3) (U : Finset ℝ) :
    ∃ P : Cloud, inputs P = 2^(8+3*U.card) ∧
      (∀ t ∈ S ∪ U, outputs P t ≤ 2^(5+3*U.card)) ∧
      ∀ t, outputs P t ≤ 2^(8+3*U.card) := by
  induction U using Finset.induction_on with
  | empty => simpa using triple_cloud S hs
  | @insert a U ha ih =>
    obtain ⟨P, hp, hP, hall⟩ := ih
    obtain ⟨B, hb, hba, hball⟩ := line_cloud a
    obtain ⟨Y, hy, hY⟩ := cloud_power B 3
    obtain ⟨R, hr, hR⟩ := product_cloud P Y
    have bound (t : ℝ) : outputs R t ≤ outputs P t * 2^3 :=
      (hR t).trans (Nat.mul_le_mul_left _ ((hY t).trans (Nat.pow_le_pow_left (hball t) _)))
    rw [card_insert_of_notMem ha,
      show 8+3*(U.card+1) = 8+3*U.card+3 by omega,
      show 5+3*(U.card+1) = 5+3*U.card+3 by omega,
      pow_add 2 (8+3*U.card), pow_add 2 (5+3*U.card)]
    refine ⟨R, by rw [hr, hp, hy, hb], ?_,
      fun t => (bound t).trans (Nat.mul_le_mul_right _ (hall t))⟩
    intro t ht
    by_cases he : t = a
    · subst t
      rw [← pow_add, show 5+3*U.card+3 = 8+3*U.card by omega]
      have h1 : outputs Y a ≤ 1 := (hY a).trans (Nat.pow_le_pow_left hba 3)
      exact (hR a).trans ((Nat.mul_le_mul (hall a) h1).trans (by simp))
    · have ht' : t ∈ S ∪ U := by simpa [he] using ht
      exact (bound t).trans (Nat.mul_le_mul_right _ (hP t ht'))

/-- Explicit counts, with one factor of eight for each extra slope. -/
theorem strict_cloud (T : Finset ℝ) (hT : 3 ≤ T.card) :
    ∃ P : Cloud, inputs P = 2^(8+3*(T.card-3)) ∧
      ∀ t ∈ T, outputs P t ≤ 2^(5+3*(T.card-3)) := by
  obtain ⟨S, hs, he⟩ := exists_subset_card_eq hT
  obtain ⟨P, hp, hP, _⟩ := extend_triple S he (T \ S)
  rw [card_sdiff_of_subset hs, he] at hp hP
  exact ⟨P, hp, fun t ht => hP t (by simp; tauto)⟩

theorem exponent_bound (T : Finset ℝ) (hT : 3 ≤ T.card) :
    finiteExponent T ≤ 1 - 3 / (3 * (T.card : ℝ) - 1) := by
  obtain ⟨P, hp, hP⟩ := strict_cloud T hT
  have hd : 1 < inputs P := by rw [hp]; exact one_lt_pow₀ (by decide) (by omega)
  have hn : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := hn
  have hm : 0 < T.sup (outputs P) := (outputs_pos hd t).trans_le (le_sup ht)
  have hu : T.sup (outputs P) ≤ 2^(5+3*(T.card-3)) := Finset.sup_le hP
  apply (exponent_le T hd).trans
  apply (div_le_iff₀ (log_pos (by exact_mod_cast hd : (1:ℝ) < inputs P))).mpr
  apply (log_le_log (by positivity : 0 < (↑(T.sup (outputs P)) : ℝ))
    (show (↑(T.sup (outputs P)) : ℝ) ≤ (2:ℝ)^(5+3*(T.card-3)) by exact_mod_cast hu)).trans
  rw [hp, Nat.cast_pow, Nat.cast_ofNat, log_pow, log_pow]
  push_cast [Nat.cast_sub hT]
  have h : (3 : ℝ) ≤ T.card := by exact_mod_cast hT
  have he : 3 * (T.card : ℝ) - 1 ≠ 0 := by linarith
  exact le_of_eq (by field_simp; ring)

theorem exponent_strict (T : Finset ℝ) (hT : 3 ≤ T.card) :
    finiteExponent T < 1 - 1 / (T.card : ℝ) := by
  have h : (3 : ℝ) ≤ T.card := by exact_mod_cast hT
  apply (exponent_bound T hT).trans_lt
  apply sub_lt_sub_left
  exact (div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

/-- Both universal inequalities in Theorem 1(3). -/
theorem projection_threshold (T : Finset ℝ) (hT : 3 ≤ T.card)
    (ht : ∀ t ∈ T, ∃ r : ℚ, (r : ℝ) = t)
    (F : ℝ → ℝ) {E : Set ℝ} (he : E ⊆ Set.Icc (0:ℝ) 1) (hE : MeasureTheory.volume E ≠ 0) :
    finiteExponent T ≤ T.sup' (card_pos.mp (by omega)) (fun t => packDim (graphProj F t '' E)) ∧
    finiteExponent T < 1 - 1 / (T.card : ℝ) :=
  ⟨packing_projection_lower T _ ht F he hE, exponent_strict T hT⟩

#print axioms strict_cloud
#print axioms exponent_bound
#print axioms projection_threshold

end Packing
