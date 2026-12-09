import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Nat

open scoped BigOperators

/-- Occurrence of the decreasing pattern of length `k) as a subsequence. -/
def ArcherCycle321.containsDecreasing (k : ℕ) (word : List ℕ) : Prop :=
  ∃ entries : List ℕ, entries.Sublist word ∧ entries.length = k ∧
    entries.Pairwise (fun a b => b < a)

/-- For a one-line list of images, read the orbit starting at 1. -/
def ArcherCycle321.standardCycle (p : List ℕ) : List ℕ :=
  (List.range p.length).map fun i => (fun x : ℕ => p.getD (x - 1) 0)^[i] 1

/-- Single cycles avoiding the two patterns in the specified representations. -/
def ArcherCycle321.avoiders (n k : ℕ) : Set (List ℕ) :=
  {p | p.Perm (List.range' 1 n) ∧ (standardCycle p).Perm (List.range' 1 n) ∧
    ¬ containsDecreasing k p ∧ ¬ containsDecreasing 3 (standardCycle p)}

/-- Successor edges constructed from matched excedance positions and values.
    The tail is numbered from 1 through `m`, with 0 reserved for the root. -/
def ArcherCycle321.edges (m : ℕ) (positions values : Finset ℕ) : List (ℕ × ℕ) :=
  let upper := values.sort
  let lower := (Finset.Icc 1 m \ values).sort
  let tail := (List.range' 1 m).map fun i =>
    let preceding := (positions.filter fun j => j < i).card
    if i ∈ positions then upper.getD preceding 0
    else lower.getD (i - 1 - preceding) 0
  (0 :: tail).zip (tail ++ [0])

/-- At each edge, count chains of `r + 1` edges ending there, with sources
    increasing and destinations decreasing along the chain. -/
def ArcherCycle321.chainCounts (arrows : List (ℕ × ℕ)) : ℕ → List ℕ
  | 0 => List.replicate arrows.length 1
  | r + 1 =>
    let previous := arrows.zip (chainCounts arrows r)
    arrows.map fun e =>
      (previous.map fun (f, count) =>
        if f.1 < e.1 ∧ e.2 < f.2 then count else 0).sum

/-- Sum over pairs of equally sized subsets with strictly ordered matched entries. -/
def ArcherCycle321.subsetSum (m k : ℕ) : ℕ :=
  let labels := Finset.Icc 1 m
  ∑ positions ∈ labels.powerset,
    ∑ values ∈ labels.powersetCard positions.card,
      if (positions.sort.zip values.sort).all (fun pair => decide (pair.1 < pair.2)) then
        if (chainCounts (edges m positions values) (k - 1)).sum = 0 then 1 else 0
      else 0

def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    let m := n - 1
    (ArcherCycle321.avoiders n k).ncard =
      if k ≤ 2 then
        if n = 1 ∧ k = 2 then 1 else 0
      else if 6 ≤ k then Nat.choose (2 * m) m / (m + 1)
      else ArcherCycle321.subsetSum m k
