import SlopeChange
import Survival

/-! Quantitative versions of the small-change deductions in Section 3.
The count of marked starts uses the maximum excess of a forward sum. -/

noncomputable section
open Finset
open scoped Classical
namespace Packing

variable {X : ℕ → ℝ → ℝ} {n l : ℕ} {r δ : ℝ}

/-- A supporting line at r converts a potential gap into an L¹ bound. -/
theorem Fair.mean_change (H : Fair X) (hr : 0 < r) {i j : ℕ} (hij : i ≤ j) :
    avg (fun x => change (X i x) (X j x)) ≤ r + ((1+r)/r) * (V X j - V X i) := by
  have hc := ((H.adapted i).later hij).pair (H.adapted j) change
  have hp := (hc.map phi).integrable
  have h := avg_le hc.integrable
    ((intervalIntegrable_const (c := r)).add (hp.const_mul ((1+r)/r))) (by
      intro x _
      let t := change (X i x) (X j x)
      have ht := phi_tangent r t
      rw [abs_of_pos hr] at ht
      have ha : r/(1+r) * (t-r) ≤ phi t := by
        linarith only [ht, phi_nonneg r, phi_nonneg (change r t)]
      have hm := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (1+r)/r)
      rw [← mul_assoc, show (1+r)/r * (r/(1+r)) = 1 by field_simp, one_mul] at hm
      change t ≤ r + (1+r)/r * phi t
      linarith only [hm])
  rw [avg_add intervalIntegrable_const (hp.const_mul _), avg_const, avg_mul] at h
  exact h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (H.change_bound hij) (by positivity)) _)

def R (X : ℕ → ℝ → ℝ) (x : ℝ) (i : ℕ) := change (X i x) (X (i+1) x)
def total (a : ℕ → ℝ) (n l : ℕ) := ∑ i ∈ range l, a (n+i)

lemma total_succ (a : ℕ → ℝ) (n l : ℕ) :
    total a n (l+1) = a n + total a (n+1) l := by
  unfold total
  rw [sum_range_succ', add_comm]
  simp only [Nat.add_zero, Nat.add_right_comm n, Nat.add_assoc]

lemma Fair.total_prefix (H : Fair X) (n l : ℕ) :
    Prefix (n+l) (fun x => total (R X x) n l) := by
  intro x y he
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  exact ((((H.adapted (n+i)).later (Nat.le_succ _)).pair (H.adapted (n+i+1)) change).later
    (show n+i+1 ≤ n+l by omega)) he

theorem Fair.total_change (H : Fair X) (hr : 0 < r) (n l : ℕ) :
    avg (fun x => total (R X x) n l) ≤ l*r + ((1+r)/r) * (V X (n+l) - V X n) := by
  induction l with
  | zero => simp [total, avg]
  | succ l ih =>
    have he : (fun x => total (R X x) n (l+1)) =
        (fun x => total (R X x) n l + R X x (n+l)) := by
      funext x
      exact sum_range_succ _ _
    have hi : Integrable01 (fun x => R X x (n+l)) := (((H.adapted (n+l)).later (Nat.le_succ _)).pair
      (H.adapted (n+l+1)) change).integrable
    rw [he, avg_add (H.total_prefix n l).integrable hi, Nat.cast_succ, ← Nat.add_assoc]
    unfold R
    unfold R at ih
    linarith only [ih, H.mean_change hr (Nat.le_succ (n+l))]

/-- Does some forward interval within the remaining l places have mean > δ? -/
def Marked (a : ℕ → ℝ) (δ : ℝ) (n l : ℕ) :=
  ∃ k ≤ l, k * δ < total a n k

def marks (a : ℕ → ℝ) (δ : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | l+1 => flag (Marked a δ n (l+1)) + marks a δ (n+1) l

private def excess (a : ℕ → ℝ) (δ : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | l+1 => max 0 (a n - δ + excess a δ (n+1) l)

private lemma excess_nonneg (a : ℕ → ℝ) (δ : ℝ) (n l : ℕ) :
    0 ≤ excess a δ n l := by
  cases l with
  | zero => exact le_rfl
  | succ => exact le_max_left _ _

private lemma excess_ge (a : ℕ → ℝ) (δ : ℝ) (n : ℕ) {k : ℕ} (hk : k ≤ l) :
    total a n k - k * δ ≤ excess a δ n l := by
  induction k generalizing n l with
  | zero => simpa [total] using excess_nonneg a δ n l
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [excess, total_succ, Nat.cast_succ]
      apply le_trans _ (le_max_right _ _)
      linarith only [ih (n+1) (show k ≤ l by omega)]

theorem marked_count (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hδ : 0 ≤ δ) (n l : ℕ) :
    δ * marks a δ n l ≤ total a n l := by
  suffices h : δ * marks a δ n l + excess a δ n l ≤ total a n l by
    linarith only [h, excess_nonneg a δ n l]
  induction l generalizing n with
  | zero => simp [marks, excess, total]
  | succ l ih =>
    rw [marks, total_succ]
    by_cases hm : Marked a δ n (l+1)
    · rw [show flag (Marked a δ n (l+1)) = 1 by simp [flag, hm]]
      obtain ⟨k, hk, h⟩ := hm
      have hp := lt_of_lt_of_le (sub_pos.mpr h) (excess_ge a δ n hk)
      rw [excess] at hp ⊢
      rw [max_eq_right (by exact (lt_of_not_ge (fun h => hp.not_ge (max_le le_rfl h))).le : 0 ≤ a n - δ + excess a δ (n+1) l)]
      linarith only [ih (n+1)]
    · rw [show flag (Marked a δ n (l+1)) = 0 by simp [flag, hm], excess, zero_add]
      have he : max 0 (a n - δ + excess a δ (n+1) l) ≤ a n + excess a δ (n+1) l :=
        max_le (add_nonneg (ha n) (excess_nonneg _ _ _ _)) (by linarith)
      linarith only [ih (n+1), he]

lemma Fair.marks_prefix (H : Fair X) (δ : ℝ) (n l : ℕ) :
    Prefix (n+l) (fun x => marks (R X x) δ n l) := by
  induction l generalizing n with
  | zero => intro x y _; rfl
  | succ l ih =>
    intro x y he
    have hm : Marked (R X x) δ n (l+1) = Marked (R X y) δ n (l+1) := by
      unfold Marked
      apply propext
      apply exists_congr
      intro k
      apply and_congr_right
      intro hk
      have eq : total (R X x) n k = total (R X y) n k :=
        (H.total_prefix n k).later (Nat.add_le_add_left hk n) he
      rw [eq]
    have ht := ih (n+1)
    rw [show n+1+l = n+(l+1) by omega] at ht
    simp only [marks, hm, ht he]

/-- Expected number of marks in [n,n+l). Take r small after bounding
the potential gap, with δ fixed. -/
theorem Fair.mark_bound (H : Fair X) (hr : 0 < r) (hδ : 0 ≤ δ) (n l : ℕ) :
    δ * avg (fun x => marks (R X x) δ n l) ≤
      l*r + ((1+r)/r) * (V X (n+l) - V X n) := by
  rw [← avg_mul]
  apply le_trans _ (H.total_change hr n l)
  apply avg_le ((H.marks_prefix δ n l).integrable.const_mul δ) (H.total_prefix n l).integrable
  intro x _
  exact marked_count _ (fun i => by unfold R change; positivity) hδ n l

#print axioms Fair.mean_change
#print axioms Fair.total_change
#print axioms marked_count
#print axioms Fair.mark_bound

end Packing
