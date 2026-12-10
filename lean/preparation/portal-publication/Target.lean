import Mathlib

open MeasureTheory Set
open scoped BigOperators

abbrev MembraneChenChow.Rank (l : ℕ) := Equiv.Perm (Fin l)
abbrev MembraneChenChow.Word (d l : ℕ) := Fin l → Fin d
abbrev MembraneChenChow.Array (R : Type) (d k : ℕ) :=
  (l : Fin (k + 1)) → MembraneChenChow.Word d l → MembraneChenChow.Rank l → R

def MembraneChenChow.blockRank {m n : ℕ}
    (α : MembraneChenChow.Rank m) (β : MembraneChenChow.Rank n) :
    MembraneChenChow.Rank (m + n) :=
  finSumFinEquiv.permCongr (α.sumCongr β)

def MembraneChenChow.shuffles (m n : ℕ) : Finset (MembraneChenChow.Rank (m + n)) :=
  Finset.univ.filter fun π =>
    (∀ i j : Fin m, i < j → π (Fin.castAdd n i) < π (Fin.castAdd n j)) ∧
      (∀ i j : Fin n, i < j → π (Fin.natAdd m i) < π (Fin.natAdd m j))

def MembraneChenChow.shuffleSum {R : Type} [AddCommMonoid R] {d m n : ℕ}
    (s : MembraneChenChow.Word d (m + n) → MembraneChenChow.Rank (m + n) → R)
    (u : MembraneChenChow.Word d m) (v : MembraneChenChow.Word d n)
    (b : MembraneChenChow.Rank (m + n)) : R :=
  ∑ p ∈ (MembraneChenChow.shuffles m n).product (MembraneChenChow.shuffles m n),
    s (Fin.append u v ∘ p.1.symm) ((p.1.symm.trans b).trans p.2)

/-- Definition 2.6 uses the inverse block permutation and the empty pair as the unit. -/
def MembraneChenChow.printedRhs {R : Type} [AddCommMonoid R] {d k : ℕ}
    (s : MembraneChenChow.Array R d k) (m n : Fin (k + 1)) (h : m.val + n.val ≤ k)
    (u : MembraneChenChow.Word d m) (v : MembraneChenChow.Word d n)
    (α : MembraneChenChow.Rank m) (β : MembraneChenChow.Rank n) : R :=
  if m.val = 0 then s n v β
  else if n.val = 0 then s m u α
  else MembraneChenChow.shuffleSum (s ⟨m.val + n.val, Nat.lt_succ_of_le h⟩)
    u v (MembraneChenChow.blockRank α β).symm

def MembraneChenChow.Printed {R : Type} [Semiring R] {d k : ℕ}
    (s : MembraneChenChow.Array R d k) : Prop :=
  ∀ (m n : Fin (k + 1)) (h : m.val + n.val ≤ k)
    (u : MembraneChenChow.Word d m) (v : MembraneChenChow.Word d n)
    (α : MembraneChenChow.Rank m) (β : MembraneChenChow.Rank n),
    s m u α * s n v β = MembraneChenChow.printedRhs s m n h u v α β

abbrev MembraneChenChow.Plane := ℝ × ℝ
abbrev MembraneChenChow.UnitInterval : Set ℝ := Icc 0 1
abbrev MembraneChenChow.Membrane (d : ℕ) := ℝ → ℝ → Fin d → ℝ

noncomputable def MembraneChenChow.gridPoint (m i : ℕ) : ℝ := (i : ℝ) / m

noncomputable def MembraneChenChow.closedStrip (m : ℕ) (i : Fin m) : Set ℝ :=
  Icc (MembraneChenChow.gridPoint m i.val) (MembraneChenChow.gridPoint m (i.val + 1))

/-- The ambient function represents a membrane by its restriction to the unit square. -/
def MembraneChenChow.PiecewiseBilinear {d : ℕ} (X : MembraneChenChow.Membrane d) : Prop :=
  ∃ (m n : ℕ), 0 < m ∧ 0 < n ∧
    ∀ (i : Fin m) (j : Fin n) (c : Fin d), ∃ (a b e f : ℝ),
      ∀ s ∈ MembraneChenChow.closedStrip m i, ∀ t ∈ MembraneChenChow.closedStrip n j,
        X s t c = a + b * s + e * t + f * s * t

noncomputable def MembraneChenChow.mixed {d : ℕ}
    (X : MembraneChenChow.Membrane d) (c : Fin d) (z : MembraneChenChow.Plane) : ℝ :=
  deriv (fun s => deriv (fun t => X s t c) z.2) z.1

abbrev MembraneChenChow.Axis (l : ℕ) := Fin l → ℝ
abbrev MembraneChenChow.Axes (l : ℕ) := MembraneChenChow.Axis l × MembraneChenChow.Axis l

def MembraneChenChow.cube (l : ℕ) : Set (MembraneChenChow.Axis l) :=
  Set.pi Set.univ fun _ => MembraneChenChow.UnitInterval

def MembraneChenChow.simplex (l : ℕ) : Set (MembraneChenChow.Axis l) :=
  MembraneChenChow.cube l ∩ {x | Monotone x}

def MembraneChenChow.coordinate {l : ℕ} (i j : Fin l) (z : MembraneChenChow.Axes l) :
    MembraneChenChow.Plane :=
  (z.1 i, z.2 j)

noncomputable def MembraneChenChow.integrand {d l : ℕ}
    (f : Fin d → MembraneChenChow.Plane → ℝ) (w : MembraneChenChow.Word d l)
    (τ : MembraneChenChow.Rank l) (z : MembraneChenChow.Axes l) : ℝ :=
  ∏ i : Fin l, f (w i) (MembraneChenChow.coordinate i (τ i) z)

noncomputable def MembraneChenChow.simplexIntegral {d l : ℕ}
    (f : Fin d → MembraneChenChow.Plane → ℝ) (w : MembraneChenChow.Word d l)
    (τ : MembraneChenChow.Rank l) : ℝ :=
  ∫ z in MembraneChenChow.simplex l ×ˢ MembraneChenChow.simplex l,
    MembraneChenChow.integrand f w τ z

noncomputable def MembraneChenChow.signature {d k : ℕ} (X : MembraneChenChow.Membrane d) :
    MembraneChenChow.Array ℝ d k := fun l w τ =>
  if l.val = 0 then 1 else MembraneChenChow.simplexIntegral (MembraneChenChow.mixed X) w τ

def MembraneChenChow.Realizes {d k : ℕ} (s : MembraneChenChow.Array ℝ d k) : Prop :=
  ∃ X : MembraneChenChow.Membrane d,
    MembraneChenChow.PiecewiseBilinear X ∧ MembraneChenChow.signature X = s

/-- Conjecture 6.10 for the shuffle identity printed in arXiv:2610.16724v1. -/
def wishpool_target_prop : Prop :=
  ∀ (d k : ℕ), 2 ≤ d → ∀ s : MembraneChenChow.Array ℝ d k,
    MembraneChenChow.Printed s → MembraneChenChow.Realizes s
