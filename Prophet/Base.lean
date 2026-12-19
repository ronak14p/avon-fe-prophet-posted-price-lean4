import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace Posted
noncomputable section
open Finset

structure Law where
  supp : Finset ℝ
  w : ℝ → ℝ
  pos : ∀ x ∈ supp, 0 ≤ w x
  mass : ∑ x ∈ supp, w x = 1

def avg (d : Law) (f : ℝ → ℝ) := ∑ x ∈ d.supp, d.w x * f x

theorem avg_const (d : Law) (c : ℝ) : avg d (fun _ => c) = c := by
  rw [avg, ← sum_mul, d.mass, one_mul]

theorem avg_mono (d : Law) {f g : ℝ → ℝ} (h : ∀ x ∈ d.supp, f x ≤ g x) :
    avg d f ≤ avg d g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (d.pos x hx)

theorem avg_add (d : Law) (f g : ℝ → ℝ) :
    avg d (fun x => f x + g x) = avg d f + avg d g := by
  simp [avg, mul_add, sum_add_distrib]

def gate (t b x : ℝ) : ℝ := if x = t then b else if t < x then 1 else 0
def q (t b : ℝ) (d : Law) := avg d (gate t b)
def excess (t : ℝ) (d : Law) := avg d fun x => max (x-t) 0
def earn (t b : ℝ) (d : Law) := avg d fun x => gate t b x * x

theorem splitEarn (t b : ℝ) (d : Law) : earn t b d = t * q t b d + excess t d := by
  unfold earn q excess avg
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  dsimp only [gate]
  split
  · subst x; simp; ring
  split
  · rename_i h; rw [max_eq_left (by linarith : 0 ≤ x-t)]; ring
  · rename_i h; rw [max_eq_right (by linarith : x-t ≤ 0)]; ring

theorem q_range {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (t : ℝ) (d : Law) :
    q t b d ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h,g⟩ := hb
  constructor
  · rw [← avg_const d 0]
    apply avg_mono
    intro x _; unfold gate; split_ifs <;> linarith
  · rw [← avg_const d 1]
    apply avg_mono
    intro x _; unfold gate; split_ifs <;> linarith

theorem ex_pos (t : ℝ) (d : Law) : 0 ≤ excess t d := by
  rw [← avg_const d 0]
  exact avg_mono d fun _ _ => le_max_right _ _

-- Realized offline optimum, with free disposal. Lists run newest first.
def best : List ℝ → ℕ → ℝ
  | [], _ => 0
  | _::_, 0 => 0
  | x::xs, k+1 => max (best xs (k+1)) (x + best xs k)

def joint : List Law → (List ℝ → ℝ) → ℝ
  | [], f => f []
  | d::ds, f => avg d fun x => joint ds (fun xs => f (x::xs))

def opt (L : List Law) (k : ℕ) := joint L fun xs => best xs k
def extra (t : ℝ) (L : List Law) := (L.map (excess t)).sum

theorem joint_mono (L : List Law) {f g : List ℝ → ℝ} (h : ∀ xs, f xs ≤ g xs) :
    joint L f ≤ joint L g := by
  induction L generalizing f g with
  | nil => exact h []
  | cons d ds ih => exact avg_mono d fun x _ => ih fun xs => h (x::xs)

theorem joint_add (L : List Law) (c : ℝ) (f : List ℝ → ℝ) :
    joint L (fun xs => c + f xs) = c + joint L f := by
  induction L generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [joint, ih]
    rw [avg_add, avg_const]

theorem joint_const (L : List Law) (c : ℝ) : joint L (fun _ => c) = c := by
  induction L with
  | nil => rfl
  | cons d ds ih => simp only [joint, ih, avg_const]

theorem opt_pos (L : List Law) (k : ℕ) : 0 ≤ opt L k := by
  rw [← joint_const L 0]
  apply joint_mono
  intro xs
  induction xs with
  | nil => simp [best]
  | cons x xs ih =>
    cases k with
    | zero => simp [best]
    | succ k => exact le_max_of_le_left ih

def overflow (t : ℝ) (xs : List ℝ) := (xs.map fun x => max (x-t) 0).sum

theorem dual_path {t : ℝ} (ht : 0 ≤ t) (xs : List ℝ) (k : ℕ) :
    best xs k ≤ k*t + overflow t xs := by
  induction xs generalizing k with
  | nil => simp [best, overflow]; positivity
  | cons x xs ih =>
    have a := le_max_right (x-t) (0:ℝ)
    have c := le_max_left (x-t) (0:ℝ)
    have e : overflow t (x::xs) = max (x-t) 0 + overflow t xs := by simp [overflow]
    rw [e]
    cases k with
    | zero =>
      have h := ih 0
      have z : best xs 0 = 0 := by cases xs <;> rfl
      rw [z] at h
      rw [best]; linarith
    | succ k =>
      rw [best]
      apply max_le
      · linarith [ih (k+1)]
      · push_cast; linarith [ih k]

theorem dual {t : ℝ} (ht : 0 ≤ t) (L : List Law) (k : ℕ) :
    opt L k ≤ k*t + extra t L := by
  have h : joint L (overflow t) = extra t L := by
    induction L with
    | nil => simp [joint,overflow,extra]
    | cons d ds ih =>
      have e (x : ℝ) : (fun xs => overflow t (x::xs)) =
          fun xs => max (x-t) 0 + overflow t xs := by funext; simp [overflow]
      rw [joint]
      simp only [e, joint_add, ih, avg_add, avg_const]
      simp [extra, excess]
  rw [← h, ← joint_add]
  exact joint_mono L fun xs => dual_path ht xs k

end
end Posted
