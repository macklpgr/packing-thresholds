import Dyadic

/-! Endpoint slopes as a dyadic martingale. A stopping rule may depend on
the entire prefix, including the current slope and any density tests. -/

noncomputable section
open Finset
namespace Packing

def slope (F : ℝ → ℝ) (n j : ℕ) :=
  2^n * (F (pt n (j+1)) - F (pt n j))

def S (F : ℝ → ℝ) (n : ℕ) (x : ℝ) := slope F n (D n x)

lemma pt_even (n j : ℕ) : pt (n+1) (2*j) = pt n j := by
  unfold pt
  push_cast
  rw [pow_succ]
  field_simp

lemma pt_right (n j : ℕ) : pt (n+1) (2*j+1+1) = pt n (j+1) := by
  rw [show 2*j+1+1 = 2*(j+1) by omega, pt_even]

lemma slope_pair (F : ℝ → ℝ) (n j : ℕ) :
    slope F (n+1) (2*j) + slope F (n+1) (2*j+1) = 2 * slope F n j := by
  unfold slope
  rw [pt_even, pt_right, pow_succ]
  ring

private lemma sum_pairs_zero (f : ℕ → ℝ) (h : ∀ j, f (2*j) + f (2*j+1) = 0)
    (m : ℕ) : ∑ i ∈ range (2*m), f i = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih, zero_add, h]

/-- The test-function formulation of the martingale property. -/
structure Fair (X : ℕ → ℝ → ℝ) : Prop where
  adapted : ∀ n, Prefix n (X n)
  cancel : ∀ n (w : ℝ → ℝ), Prefix n w →
    avg (fun x => w x * (X (n+1) x - X n x)) = 0

variable {X : ℕ → ℝ → ℝ}

lemma S_prefix (F : ℝ → ℝ) (n : ℕ) : Prefix n (S F n) :=
  fun _ _ e => congrArg (slope F n) e

theorem slopes_fair (F : ℝ → ℝ) : Fair (S F) := by
  refine ⟨S_prefix F, ?_⟩
  intro n w hw
  have hp := (hw.later n.le_succ).pair
    ((S_prefix F (n+1)).pair ((S_prefix F n).later n.le_succ) (· - ·)) (· * ·)
  rw [hp.average, pow_succ (2:ℕ), Nat.mul_comm]
  apply sum_pairs_zero
  intro j
  have he : D n (pt (n+1) (2*j)) = j := by rw [pt_even, bin_pt]
  have ho : D n (pt (n+1) (2*j+1)) = j := by
    rw [← parent, bin_pt]
    omega
  rw [hw (ho.trans he.symm)]
  unfold S
  rw [he, ho, bin_pt, bin_pt, show slope F (n+1) (2*j+1) =
    2 * slope F n j - slope F (n+1) (2*j) by linarith [slope_pair F n j]]
  ring

theorem Fair.cancel_block (H : Fair X) {i j : ℕ} (hij : i ≤ j)
    {w : ℝ → ℝ} (hw : Prefix i w) :
    avg (fun x => w x * (X j x - X i x)) = 0 := by
  induction hij with
  | refl => simp [avg]
  | @step k hk ih =>
    have ha := (hw.later (Nat.le_succ_of_le hk)).pair
      ((H.adapted (k+1)).pair ((H.adapted k).later k.le_succ) (· - ·)) (· * ·)
    have hb := (hw.later hk).pair
      ((H.adapted k).pair ((H.adapted i).later hk) (· - ·)) (· * ·)
    rw [show (fun x => w x * (X (k+1) x - X i x)) =
      (fun x => w x * (X (k+1) x - X k x) + w x * (X k x - X i x)) by funext; ring,
      avg_add ha.integrable hb.integrable, H.cancel k w (hw.later hk), ih, add_zero]

/-- Execute the increment from n to n+1 just on live prefixes. -/
def stopped (X : ℕ → ℝ → ℝ) (live : ℕ → ℕ → Bool) : ℕ → ℝ → ℝ
  | 0, x => X 0 x
  | n+1, x => stopped X live n x +
      if live n (D n x) then X (n+1) x - X n x else 0

theorem Fair.stop (H : Fair X) (live : ℕ → ℕ → Bool) : Fair (stopped X live) := by
  constructor
  · intro n
    induction n with
    | zero => exact H.adapted 0
    | succ n ih =>
      intro x y h
      have he : D n x = D n y := by rw [← parent, ← parent n y, h]
      rw [stopped, stopped, ih he, he, H.adapted (n+1) h, H.adapted n he]
  · intro n w hw
    let v (x : ℝ) := if live n (D n x) then w x else 0
    have hv : Prefix n v := by
      intro x y h
      unfold v
      rw [hw h, h]
    convert H.cancel n v hv using 2
    funext x
    simp only [stopped, v]
    split <;> ring

/-- A test at level j stops at j itself. The root is always live. -/
def survives (test : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, j => survives test n (j/2) && test (n+1) j

def T (F : ℝ → ℝ) (test : ℕ → ℕ → Bool) := stopped (S F) (survives test)

lemma T_live (F : ℝ → ℝ) (test : ℕ → ℕ → Bool) (n : ℕ) (x : ℝ)
    (h : survives test n (D n x) = true) : T F test n x = S F n x := by
  unfold T
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [survives, Bool.and_eq_true, parent] at h
    rw [stopped, ih h.1, h.1, ite_eq_left rfl]
    ring

theorem stopped_slopes_fair (F : ℝ → ℝ) (test : ℕ → ℕ → Bool) : Fair (T F test) :=
  (slopes_fair F).stop (survives test)

def energy (X : ℕ → ℝ → ℝ) (n : ℕ) := avg (fun x => X n x ^ 2)

lemma Fair.diff_prefix (H : Fair X) (n : ℕ) :
    Prefix (n+1) (fun x => X (n+1) x - X n x) :=
  (H.adapted (n+1)).pair ((H.adapted n).later n.le_succ) (· - ·)

theorem Fair.energy_step (H : Fair X) (n : ℕ) :
    avg (fun x => (X (n+1) x - X n x)^2) = energy X (n+1) - energy X n := by
  have hw := (H.adapted n).map (2 * ·)
  have hc := H.cancel n _ hw
  have ha := ((H.diff_prefix n).map (· ^ 2)).integrable
  have hb := ((hw.later n.le_succ).pair (H.diff_prefix n) (· * ·)).integrable
  unfold energy
  rw [← avg_sub ((H.adapted (n+1)).map (· ^ 2)).integrable
    ((H.adapted n).map (· ^ 2)).integrable]
  rw [show (fun x => X (n+1) x ^ 2 - X n x ^ 2) =
      (fun x => (X (n+1) x - X n x)^2 + 2 * X n x * (X (n+1) x - X n x)) by
        funext; ring, avg_add ha hb, hc, add_zero]

theorem Fair.square_function (H : Fair X) (M : ℕ) :
    ∑ i ∈ range M, avg (fun x => (X (i+1) x - X i x)^2) =
      energy X M - energy X 0 := by
  simp_rw [H.energy_step]
  exact sum_range_sub (energy X) M

#print axioms slopes_fair
#print axioms stopped_slopes_fair
#print axioms Fair.square_function

end Packing
