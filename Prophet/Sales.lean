import Prophet.Base
namespace Posted
noncomputable section

def step (k j : ℕ) := if j < k then j+1 else j
def room (k j : ℕ) : ℝ := if j < k then 1 else 0

def walk (k : ℕ) (t b : ℝ) : List Law → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | d::L, f => (1-q t b d)*walk k t b L f + q t b d*walk k t b L (fun j => f (step k j))

def a (k : ℕ) (t b : ℝ) (L : List Law) := walk k t b L (room k)
def m (k : ℕ) (t b : ℝ) (L : List Law) := walk k t b L Nat.cast
def s (k : ℕ) (t b : ℝ) (L : List Law) := walk k t b L fun j => (j:ℝ)^2

def tally (k : ℕ) (t b : ℝ) (f : Law → ℝ) : List Law → ℝ
  | [] => 0
  | d::L => tally k t b f L + a k t b L * f d

def online (k : ℕ) (t b : ℝ) := tally k t b (earn t b)
def rent (k : ℕ) (t b : ℝ) := tally k t b (excess t)

variable (k : ℕ) (t b : ℝ) (L : List Law)

theorem walk_lin (f g : ℕ → ℝ) (c u v : ℝ) :
    walk k t b L (fun j => c + u*f j + v*g j) =
    c + u*walk k t b L f + v*walk k t b L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons d L ih => simp only [walk, ih]; ring

theorem walk_const (c : ℝ) : walk k t b L (fun _ => c) = c := by
  induction L with
  | nil => rfl
  | cons d L ih => simp only [walk, ih]; ring

variable {b} (hb : b ∈ Set.Icc (0:ℝ) 1)
include hb in
theorem walk_mono {f g : ℕ → ℝ} (h : ∀ j ≤ k, f j ≤ g j) :
    walk k t b L f ≤ walk k t b L g := by
  induction L generalizing f g with
  | nil => exact h 0 (Nat.zero_le _)
  | cons d L ih =>
    obtain ⟨h₁,h₂⟩ := q_range hb t d
    rw [walk,walk]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih h) (by linarith))
      (mul_le_mul_of_nonneg_left (ih ?_) h₁)
    intro j hj; apply h; unfold step; split <;> omega

include hb in
theorem a_range : a k t b L ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [← walk_const k t b L 0]
    apply walk_mono k t L hb; intro j _; unfold room; split <;> norm_num
  · rw [← walk_const k t b L 1]
    apply walk_mono k t L hb; intro j _; unfold room; split <;> norm_num

include hb in
theorem a_drop (d : Law) : a k t b (d::L) ≤ a k t b L := by
  have h : walk k t b L (fun j => room k (step k j)) ≤ walk k t b L (room k) := by
    apply walk_mono k t L hb
    intro j hj; unfold step room; split_ifs <;> norm_num
  unfold a; rw [walk]
  linarith [mul_le_mul_of_nonneg_left h (q_range hb t d).1]

theorem m_add (d : Law) : m k t b (d::L) = m k t b L + q t b d * a k t b L := by
  have h : (fun j => (step k j : ℝ)) =
      fun j : ℕ => (0:ℝ) + 1*(j:ℝ) + 1*room k j := by
    funext j; unfold step room; split <;> simp
  unfold m a; rw [walk,h,walk_lin]; ring

theorem decomposition : online k t b L = t*m k t b L + rent k t b L := by
  unfold online rent
  induction L with
  | nil => simp [tally,m,walk]
  | cons d L ih => rw [tally,tally,ih,splitEarn,m_add]; ring

include hb in
theorem rent_bound : a k t b L * extra t L ≤ rent k t b L := by
  induction L with
  | nil => simp [extra,rent,tally]
  | cons d L ih =>
    have h : 0 ≤ extra t (d::L) := List.sum_nonneg (by
      intro x hx; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx; exact ex_pos _ _)
    refine (mul_le_mul_of_nonneg_right (a_drop k t L hb d) h).trans ?_
    have e : extra t (d::L) = excess t d + extra t L := by simp [extra]
    unfold rent at *
    rw [e, tally]; linarith

include hb in
theorem guarantee (ht : 0 ≤ t) {r : ℝ} (hr : 0 ≤ r)
    (hu : r*k ≤ m k t b L) (ha : r ≤ a k t b L) :
    r * opt L k ≤ online k t b L := by
  have hx : 0 ≤ extra t L := List.sum_nonneg (by
    intro x hx; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx; exact ex_pos _ _)
  rw [decomposition]
  linarith [mul_le_mul_of_nonneg_left (dual ht L k) hr,
    mul_le_mul_of_nonneg_right hu ht, mul_le_mul_of_nonneg_right ha hx, rent_bound k t L hb]

theorem one_sum : m 1 t b L + a 1 t b L = 1 := by
  induction L with
  | nil => simp [m,a,walk,room]
  | cons d L ih =>
    rw [m_add]
    have e : (fun j => room 1 (step 1 j)) = fun _ => (0:ℝ) := by
      funext j; unfold step room; split_ifs <;> first | rfl | omega
    unfold a at *
    rw [walk,e,walk_const]; linarith

include hb in
theorem half (he : t = opt L 1 / 2) : opt L 1 / 2 ≤ online 1 t b L := by
  have ht : 0 ≤ t := by linarith [opt_pos L 1]
  have h := dual ht L 1
  norm_num at h
  rw [decomposition]
  linarith [mul_le_mul_of_nonneg_left (show t ≤ extra t L by linarith) (a_range 1 t L hb).1,
    rent_bound 1 t L hb, congrArg (fun x => t*x) (one_sum t L (b:=b))]

theorem walk_perm {M : List Law} (h : L.Perm M) (f : ℕ → ℝ) :
    walk k t b L f = walk k t b M f := by
  induction h generalizing f with
  | nil => rfl
  | cons _ _ ih => simp only [walk,ih]
  | swap => simp only [walk]; ring
  | trans _ _ ih jh => exact (ih _).trans (jh _)

theorem exchange (d e : Law) :
    online k t b (d::e::L) - online k t b (e::d::L) =
    (a k t b L - walk k t b L (fun j => room k (step k j))) *
    (q t b d * earn t b e - q t b e * earn t b d) := by
  simp only [online,tally,a,walk]; ring

end
end Posted
