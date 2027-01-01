import FiniteDirections

/-! Finite products can be encoded in the plane with no collisions in the input.
Only upper bounds on the projected counts are needed. -/

noncomputable section
namespace Packing
open Finset

private def joinPoint (u : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  (p.1.1 + u * p.2.1, p.1.2 + u * p.2.2)

private def combine (u : ℝ) (z : ℝ × ℝ) := z.1 + u * z.2

lemma separate_pairs (A : Finset (ℝ × ℝ)) :
    ∃ u : ℝ, Set.InjOn (combine u) ↑A := by
  let bad := (A ×ˢ A).image fun w => (w.2.1 - w.1.1) / (w.1.2 - w.2.2)
  obtain ⟨u, hu⟩ := bad.finite_toSet.exists_notMem
  refine ⟨u, fun x hx y hy he => ?_⟩
  unfold combine at he
  have h : x.2 = y.2 := by
    by_contra hne
    apply hu
    refine mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx, hy⟩, ?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr hne)).mpr (by dsimp; linarith)
  rw [h] at he
  exact Prod.ext (add_right_cancel he) h

theorem product_cloud (P Q : Cloud) :
    ∃ R : Cloud, inputs R = inputs P * inputs Q ∧
      ∀ t, outputs R t ≤ outputs P t * outputs Q t := by
  let A := P.image Prod.fst ×ˢ Q.image Prod.fst
  obtain ⟨u, hu⟩ := separate_pairs A
  let R := (P ×ˢ Q).image (joinPoint u)
  have hsub (t : ℝ) : R.image (proj t) ⊆
      (P.image (proj t) ×ˢ Q.image (proj t)).image (combine u) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨⟨p,q⟩, hpq, rfl⟩ := mem_image.mp hw
    obtain ⟨hp, hq⟩ := mem_product.mp hpq
    exact mem_image.mpr ⟨(proj t p, proj t q),
      mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hq⟩,
      by simp only [proj, combine, joinPoint]; ring⟩
  refine ⟨R, ?_, fun t => (card_le_card (hsub t)).trans
    (card_image_le.trans (card_product ..).le)⟩
  have he : R.image Prod.fst = A.image (combine u) := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      obtain ⟨⟨p,q⟩, hpq, rfl⟩ := mem_image.mp hw
      obtain ⟨hp, hq⟩ := mem_product.mp hpq
      exact mem_image.mpr ⟨(p.1, q.1),
        mem_product.mpr ⟨mem_image.mpr ⟨p, hp, rfl⟩, mem_image.mpr ⟨q, hq, rfl⟩⟩, rfl⟩
    · intro hx
      obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hx
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      change a ∈ P.image Prod.fst at ha
      change b ∈ Q.image Prod.fst at hb
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨joinPoint u (p,q), mem_image.mpr ⟨(p,q), (mem_product.mpr ⟨hp,hq⟩), rfl⟩, rfl⟩
  unfold inputs
  rw [he, card_image_of_injOn hu]
  exact card_product ..

theorem cloud_power (P : Cloud) (k : ℕ) :
    ∃ R : Cloud, inputs R = inputs P ^ k ∧
      ∀ t, outputs R t ≤ outputs P t ^ k := by
  induction k with
  | zero =>
    refine ⟨{(0,0)}, by simp [inputs], fun t => by simp [outputs]⟩
  | succ k ih =>
    obtain ⟨Q, hQ, hq⟩ := ih
    obtain ⟨R, hR, hr⟩ := product_cloud Q P
    exact ⟨R, by rw [hR, hQ, pow_succ], fun t => by
      rw [pow_succ]; exact (hr t).trans (Nat.mul_le_mul_right _ (hq t))⟩

lemma line_cloud (e : ℝ) :
    ∃ P : Cloud, inputs P = 2 ∧ outputs P e ≤ 1 ∧ ∀ t, outputs P t ≤ 2 := by
  refine ⟨{(0,0), (1,-e)}, by simp [inputs], by simp [outputs, proj], fun t => ?_⟩
  exact card_image_le.trans (by simp)

private lemma three_outputs {a b c : ℝ} : ({a,b,c} : Finset ℝ).card ≤ 3 :=
  (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
    (Nat.succ_le_succ (card_singleton _).le)))

/-- Parallelogram with two collapsed sides and a collapsed diagonal. -/
lemma parallelogram_cloud (b c e : ℝ) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (hm : e - b ≠ -(e - c)) :
    ∃ P : Cloud, inputs P = 4 ∧ outputs P b ≤ 2 ∧ outputs P c ≤ 2 ∧
      outputs P e ≤ 3 ∧ ∀ t, outputs P t ≤ 4 := by
  let g := (e-b)/(e-c)
  have hg : g * (e-c) = e-b := div_mul_cancel₀ _ (sub_ne_zero.mpr hce.symm)
  have h0 : g ≠ 0 := by intro h; rw [h, zero_mul] at hg; exact hbe (by linarith)
  have h1 : g ≠ 1 := by intro h; rw [h, one_mul] at hg; exact hbc (by linarith)
  have hn : 0 ≠ 1+g := by
    intro h
    rw [show g = -1 by linarith, neg_one_mul] at hg
    exact hm hg.symm
  let P : Cloud := {(0,0), (1,-b), (g,-c*g), (1+g,-b-c*g)}
  refine ⟨P, ?_, ?_, ?_, ?_, fun t => card_image_le.trans ?_⟩
  · simp [P, inputs, h0.symm, h1.symm, hn, h0]
  · have he : P.image (proj b) = {0, -c*g+b*g} := by
      simp only [P, image_insert, image_singleton, proj]
      rw [show -b - c*g + b*(1+g) = -c*g+b*g by ring]
      simp
    unfold outputs
    rw [he]
    exact (card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)
  · have he : P.image (proj c) = {0, -b+c} := by
      simp only [P, image_insert, image_singleton, proj]
      rw [show -b - c*g + c*(1+g) = -b+c by ring]
      ext x
      simp
    unfold outputs
    rw [he]
    exact (card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)
  · unfold outputs
    simp only [P, image_insert, image_singleton, proj]
    rw [show -c*g + e*g = -b + e*1 by linarith, insert_idem]
    exact three_outputs
  · simp [P, h0.symm, h1.symm, hn, h0]

end Packing
