import DirectionProducts
import Mathlib.MeasureTheory.Function.Floor

/-! A random dilation followed by reduction modulo B fills a fixed fraction of the digits.
Dilation is sampled from a sufficiently long interval, depending on the finite input. -/

noncomputable section
namespace Packing
open Finset MeasureTheory

def digit (B : ℕ) (u x : ℝ) : ℤ := ⌊u*x⌋ % (B : ℤ)

lemma digit_range {B : ℕ} (hb : 0 < B) (u x : ℝ) :
    0 ≤ digit B u x ∧ digit B u x < B := by
  have h : (0:ℤ) < B := by exact_mod_cast hb
  exact ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h⟩

private def hit (B : ℕ) (L x y : ℝ) : Set ℝ :=
  {s | digit B (s*L) x = digit B (s*L) y}

private lemma measurable_hit (B : ℕ) (L x y : ℝ) : MeasurableSet (hit B L x y) := by
  have h (z : ℝ) : Measurable (fun s => digit B (s*L) z) :=
    (measurable_of_countable (fun a : ℤ => a % (B : ℤ))).comp
      ((measurable_id.mul_const L).mul_const z).floor
  exact measurableSet_eq_fun (h x) (h y)

private lemma collision_length {B : ℕ} (hb : 0 < B) {L x y : ℝ}
    (h : (B : ℝ) ≤ L * (x-y)) :
    volume.real (hit B L x y ∩ Set.Icc 0 1) ≤ 10 / (B : ℝ) := by
  let d := L * (x-y)
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  have hd : 0 < d := hb'.trans_le h
  have h1 : (1:ℝ) ≤ B := by exact_mod_cast hb
  let K : ℤ := ⌊(d+1) / B⌋
  let I := Finset.Icc (-K) K
  let cell := fun k : ℤ => Set.Icc (((k : ℝ)*B-1)/d) (((k : ℝ)*B+1)/d)
  have hs : hit B L x y ∩ Set.Icc 0 1 ⊆ ⋃ k ∈ I, cell k := by
    rintro s ⟨hs, hs₀, hs₁⟩
    let X := s*L*x
    let Y := s*L*y
    let k : ℤ := ⌊X⌋ / B - ⌊Y⌋ / B
    have he : ⌊X⌋ - ⌊Y⌋ = k * B := by
      change ⌊X⌋ % (B : ℤ) = ⌊Y⌋ % (B : ℤ) at hs
      unfold k
      rw [sub_mul, mul_comm (_ / _), mul_comm (⌊Y⌋ / _)]
      linarith only [hs, Int.emod_add_mul_ediv ⌊X⌋ B, Int.emod_add_mul_ediv ⌊Y⌋ B]
    have hek : (⌊X⌋ : ℝ) - ⌊Y⌋ = k * (B : ℝ) := by exact_mod_cast he
    have hexy : X - Y = s * d := by unfold X Y d; ring
    have hk : (k : ℝ)*B - 1 ≤ s*d ∧ s*d ≤ (k : ℝ)*B + 1 := by
      constructor <;> linarith only [hek, hexy, Int.floor_le X, Int.floor_le Y,
        Int.lt_floor_add_one X, Int.lt_floor_add_one Y]
    refine Set.mem_iUnion₂.mpr ⟨k, mem_Icc.mpr ?_, (div_le_iff₀ hd).mpr hk.1,
      (le_div_iff₀ hd).mpr hk.2⟩
    have hpos := mul_nonneg hs₀ hd.le
    have hle := mul_le_of_le_one_left hd.le hs₁
    rw [neg_le, Int.le_floor, Int.le_floor, Int.cast_neg, le_div_iff₀ hb', le_div_iff₀ hb']
    constructor <;> linarith [hk.1,hk.2]
  have hf : volume (⋃ i ∈ I, cell i) ≠ ⊤ := by
    refine ne_of_lt ((measure_biUnion_finset_le I cell).trans_lt ?_)
    exact ENNReal.sum_lt_top.mpr fun i _ => by simp [cell, Real.volume_Icc]
  have hk : 0 ≤ K := Int.floor_nonneg.mpr (by positivity)
  have hi : (I.card : ℝ) * B ≤ 5 * d := by
    rw [show I = Finset.Icc (-K) K from rfl, Int.card_Icc, ← Int.cast_natCast (R := ℝ),
      Int.toNat_of_nonneg (by omega)]
    push_cast
    have he := (le_div_iff₀ hb').mp (show (K : ℝ) ≤ (d+1)/B from Int.floor_le _)
    change (B : ℝ) ≤ d at h
    linarith
  apply (measureReal_mono hs hf).trans
  apply (measureReal_biUnion_finset_le I cell).trans
  have hv (i : ℤ) : volume.real (cell i) = 2/d := by
    rw [Real.volume_real_Icc, ← sub_div, show (i : ℝ) * B + 1 - (i * B - 1) = 2 by ring,
      max_eq_left (by positivity)]
  simp only [hv, sum_const, nsmul_eq_mul, ← mul_div_assoc]
  exact (div_le_div_iff₀ hd hb').mpr (by linarith)

private def cost (B : ℕ) (L x y s : ℝ) : ℝ :=
  if digit B (s*L) x = digit B (s*L) y then 1 else 0

private lemma cost_id (B : ℕ) (L x y : ℝ) :
    cost B L x y = (hit B L x y).indicator (1 : ℝ → ℝ) := by
  funext s
  by_cases h : digit B (s*L) x = digit B (s*L) y <;> simp [cost, Set.indicator, hit, h]

private lemma cost_int (B : ℕ) (L x y : ℝ) :
    IntegrableOn (cost B L x y) (Set.Icc 0 1) := by
  rw [cost_id]
  exact (integrable_const (1:ℝ)).indicator (measurable_hit ..)

private lemma cost_avg {B : ℕ} (hb : 0 < B) {L x y : ℝ}
    (h : (B : ℝ) ≤ L * |x-y|) :
    (∫ s in Set.Icc (0:ℝ) 1, cost B L x y s) ≤ 10 / (B : ℝ) := by
  rw [cost_id, integral_indicator_one (measurable_hit ..), measureReal_def,
    Measure.restrict_apply (measurable_hit ..)]
  rcases le_total y x with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    exact collision_length hb h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    rw [show hit B L x y = hit B L y x by ext; simp [hit, eq_comm]]
    exact collision_length hb h

private lemma few_collisions (X : Finset ℝ) {B : ℕ} (hx : X.card = B) (hb : 0 < B) :
    ∃ u : ℝ, (∑ x ∈ X, ∑ y ∈ X, if digit B u x = digit B u y then (1:ℝ) else 0) ≤ 12 * B := by
  have hL : ∀ᶠ L : ℝ in Filter.atTop, ∀ x ∈ X, ∀ y ∈ X,
      x ≠ y → (B : ℝ) ≤ L * |x-y| := by
    apply (Filter.eventually_all_finset X).mpr
    intro x _
    apply (Filter.eventually_all_finset X).mpr
    intro y _
    filter_upwards [Filter.eventually_ge_atTop ((B : ℝ) / |x-y|)] with L h hxy
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mp h
  obtain ⟨L, hL'⟩ := hL.exists
  let I := Set.Icc (0:ℝ) 1
  have hint (x : ℝ) : IntegrableOn (fun s => ∑ y ∈ X, cost B L x y s) I :=
    integrable_finsetSum X fun y _ => cost_int B L x y
  have havg (x : ℝ) (hx' : x ∈ X) :
      (∫ s in I, ∑ y ∈ X, cost B L x y s) ≤ 11 := by
    rw [integral_finsetSum X (fun y _ => cost_int B L x y)]
    calc
      _ ≤ ∑ y ∈ X, ((if x = y then (1:ℝ) else 0) + 10 / (B : ℝ)) := by
        apply sum_le_sum
        intro y hy
        by_cases he : x = y
        · subst y
          simp [cost, Real.volume_real_Icc]
          positivity
        · rw [ite_eq_right he, zero_add]
          exact cost_avg hb (hL' x hx' y hy he)
      _ = 11 := by
        rw [sum_add_distrib, sum_ite_eq, ite_eq_left hx', sum_const, hx, nsmul_eq_mul,
          mul_div_cancel₀ _ (by positivity : (B : ℝ) ≠ 0)]
        norm_num
  by_contra! h
  have hi : IntegrableOn (fun s => ∑ x ∈ X, ∑ y ∈ X, cost B L x y s) I :=
    integrable_finsetSum X fun x _ => hint x
  have he : (∫ _ in I, (12:ℝ) * B) ≤
      ∫ s in I, ∑ x ∈ X, ∑ y ∈ X, cost B L x y s :=
    setIntegral_mono_on (integrableOn_const (by simp [I, Real.volume_Icc])) hi
      measurableSet_Icc fun s _ => (h (s*L)).le
  rw [integral_finsetSum X (fun x _ => hint x)] at he
  have hle := he.trans (sum_le_sum havg)
  simp [I, Real.volume_real_Icc, hx] at hle
  linarith [show 0 < (B:ℝ) by positivity]

/-- Dilation and reduction mod B hit at least B/12 digits. -/
theorem dense_digits (X : Finset ℝ) {B : ℕ} (hx : X.card = B) (hb : 0 < B) :
    ∃ u : ℝ, B ≤ 12 * (X.image (digit B u)).card := by
  obtain ⟨u, hu⟩ := few_collisions X hx hb
  let f := digit B u
  let N := fun i => ((X.filter fun x => f x = i).card : ℝ)
  have he : ∑ i ∈ X.image f, N i = (B:ℝ) := by
    unfold N
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun x hx' => mem_image_of_mem f hx'), hx]
  have hs : ∑ i ∈ X.image f, N i ^ 2 ≤ 12 * B := by
    rw [sum_image' (fun x => N (f x)) (by
      intro i _
      rw [sum_congr rfl (g := fun _ => N (f i)) (fun x h => by rw [(mem_filter.mp h).2])]
      rw [sum_const, nsmul_eq_mul, sq])]
    apply le_trans _ hu
    apply sum_le_sum
    intro x _
    simp only [sum_boole, N, f]
    exact le_of_eq (by congr 2; ext; simp [eq_comm])
  have hcs := sum_mul_sq_le_sq_mul_sq (X.image f) (fun _ => (1:ℝ)) N
  simp only [one_mul, he, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have ht := hcs.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  have hr : (B:ℝ) ≤ 12 * (X.image f).card :=
    le_of_mul_le_mul_right (by linarith only [ht]) (by positivity : (0:ℝ) < B)
  exact ⟨u, by exact_mod_cast hr⟩

#print axioms dense_digits

end Packing
