import Prophet.Revenue
namespace Posted
noncomputable section
open Finset

abbrev Alloc := List ℝ → List Bool
abbrev Pay := List ℝ → List ℝ

def tailOf {α : Type} (F : List ℝ → List α) (x : ℝ) := fun xs => (F (x::xs)).tail
def firstOf {α : Type} (F : List ℝ → List α) (z : α) (xs : List ℝ) :=
  fun x => (F (x::xs)).headD z

def Truth (tight : Bool) : List Buyer → Alloc → Pay → Prop
  | [], _, _ => True
  | d::D, A, P =>
    (∀ xs, IC d (firstOf A false xs) (firstOf P 0 xs) ∧
      (tight → avg d.toLaw (firstOf P 0 xs) = net d (firstOf A false xs))) ∧
    ∀ x, Truth tight D (tailOf A x) (tailOf P x)

def Stable : List Buyer → Alloc → Prop
  | [], _ => True
  | d::D, A =>
    (∀ xs, ∀ x ∈ d.supp, ∀ y ∈ d.supp, d.phi x ≤ d.phi y →
       firstOf A false xs x = true → firstOf A false xs y = true) ∧
    ∀ x, Stable D (tailOf A x)

theorem realize (D : List Buyer) (A : Alloc) (h : Stable D A) : ∃ P, Truth true D A P := by
  induction D generalizing A with
  | nil => exact ⟨fun _ => [],trivial⟩
  | cons d D ih =>
    rw [Stable] at h
    choose p hp he using fun xs => critical d _ (h.1 xs)
    choose Q hQ using fun x => ih _ (h.2 x)
    refine ⟨fun vs => match vs with
      | [] => []
      | x::xs => p xs x :: Q x xs, ?_⟩
    rw [Truth]
    exact ⟨fun xs => ⟨hp xs,fun _ => he xs⟩,hQ⟩

def raw (D : List Buyer) := D.map Buyer.toLaw
def scores (D : List Buyer) := D.map Buyer.law

def types : List Buyer → List ℝ → List ℝ
  | [], _ => []
  | d::D, xs => d.phi (xs.headD 0) :: types D xs.tail

def dot : List ℝ → List Bool → ℝ
  | [], _ => 0
  | x::xs, z => (if z.headD false then x else 0) + dot xs z.tail

def paid : List Buyer → List ℝ → ℝ
  | [], _ => 0
  | _::D, z => z.headD 0 + paid D z.tail

def revenue (D : List Buyer) (P : Pay) := joint (raw D) fun xs => paid D (P xs)
def value (D : List Buyer) (A : Alloc) := joint (raw D) fun xs => dot (types D xs) (A xs)

theorem change_vars (D : List Buyer) (f : List ℝ → ℝ) :
    joint (scores D) f = joint (raw D) (fun xs => f (types D xs)) := by
  induction D generalizing f with
  | nil => rfl
  | cons d D ih =>
    change avg d.law (fun x => joint (scores D) (fun xs => f (x::xs))) = _
    rw [push]
    simp only [ih]; rfl

theorem joint_sum (L : List Law) (f g : List ℝ → ℝ) :
    joint L (fun xs => f xs + g xs) = joint L f + joint L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons d D ih => simp only [joint,ih,avg_add]

theorem swap_avg (d : Law) (L : List Law) (f : ℝ → List ℝ → ℝ) :
    avg d (fun x => joint L (f x)) = joint L (fun xs => avg d (fun x => f x xs)) := by
  induction L generalizing f with
  | nil => rfl
  | cons e L ih =>
    simp only [joint]
    have h (y : ℝ) := ih (fun x xs => f x (y::xs))
    simp only [← h]
    unfold avg; simp only [mul_sum]
    rw [sum_comm]; apply sum_congr rfl; intro y _
    apply sum_congr rfl; intros; ring

theorem payment_rule (D : List Buyer) (A : Alloc) (P : Pay) (b : Bool) (h : Truth b D A P) :
    revenue D P ≤ value D A ∧ (b → revenue D P = value D A) := by
  induction D generalizing A P with
  | nil => exact ⟨le_rfl,fun _ => rfl⟩
  | cons d D ih =>
    rw [Truth] at h
    have er : revenue (d::D) P =
        joint (raw D) (fun xs => avg d.toLaw (firstOf P 0 xs)) +
        avg d.toLaw (fun x => revenue D (tailOf P x)) := by
      change avg d.toLaw (fun x => joint (raw D) (fun xs =>
        (P (x::xs)).headD 0 + paid D ((P (x::xs)).tail))) = _
      simp only [joint_sum,avg_add]
      rw [swap_avg]; rfl
    have ev : value (d::D) A =
        joint (raw D) (fun xs => net d (firstOf A false xs)) +
        avg d.toLaw (fun x => value D (tailOf A x)) := by
      change avg d.toLaw (fun x => joint (raw D) (fun xs =>
        (if (A (x::xs)).headD false then d.phi x else 0) +
        dot (types D xs) ((A (x::xs)).tail))) = _
      simp only [joint_sum,avg_add]
      rw [swap_avg]; rfl
    rw [er,ev]
    refine ⟨add_le_add (joint_mono _ fun xs => revenue_le d _ _ (h.1 xs).1)
      (avg_mono _ fun x _ => (ih _ _ (h.2 x)).1),fun hb => ?_⟩
    simp only [fun xs => (h.1 xs).2 hb,fun x => (ih _ _ (h.2 x)).2 hb]

def chooseBest : List ℝ → ℕ → List Bool
  | [], _ => []
  | _::_, 0 => []
  | x::xs, k+1 => if best xs (k+1) ≤ x + best xs k then true :: chooseBest xs k
                  else false :: chooseBest xs (k+1)

theorem winner (xs : List ℝ) (k : ℕ) :
    (chooseBest xs k).count true ≤ k ∧ dot xs (chooseBest xs k) = best xs k := by
  induction xs generalizing k with
  | nil => simp [chooseBest,best,dot]
  | cons x xs ih =>
    cases k with
    | zero =>
      have e : best xs 0 = 0 := by cases xs <;> rfl
      have g : chooseBest xs 0 = [] := by cases xs <;> rfl
      have l := (ih 0).2
      rw [g,e] at l
      simp [chooseBest,best,dot,l]
    | succ k =>
      rw [chooseBest,best]; split
      · rename_i h; simp [dot,max_eq_right h,(ih k).2,(ih k).1]
      · rename_i h; simp [dot,max_eq_left (le_of_not_ge h),(ih (k+1)).2,(ih (k+1)).1]

theorem capBound (xs : List ℝ) (z : List Bool) (k : ℕ) (h : z.count true ≤ k) :
    dot xs z ≤ best xs k := by
  induction xs generalizing z k with
  | nil => simp [dot,best]
  | cons x xs ih =>
    have e : best xs 0 = 0 := by cases xs <;> rfl
    cases z with
    | nil =>
      have l := ih [] k (by simp)
      cases k with
      | zero => simpa [dot,best,e] using l
      | succ k => simp only [dot,best,List.headD,List.tail, Bool.false_eq_true,if_false,zero_add]; exact le_max_of_le_left l
    | cons b z =>
      cases b with
      | false =>
        simp at h
        have l := ih z k h
        cases k with
        | zero => simpa [dot,best,e] using l
        | succ k => simp only [dot,best,List.headD,List.tail, Bool.false_eq_true,if_false,zero_add]; exact le_max_of_le_left l
      | true =>
        rw [List.count_cons_self] at h
        cases k with
        | zero => omega
        | succ k =>
          simp only [dot,best,List.headD,List.tail, if_true]; apply le_max_of_le_right; exact
            (add_le_add_right (ih z k (by omega)) x)

theorem switch (u v : List ℝ) (x y : ℝ) (z : List Bool) :
    dot (u ++ x::v) z - dot (u ++ y::v) z =
      if (z.drop u.length).headD false then x-y else 0 := by
  induction u generalizing z with
  | nil => simp only [List.nil_append,List.length_nil,List.drop_zero,dot]; split <;> ring
  | cons a u ih =>
    simp only [List.cons_append,dot,add_sub_add_left_eq_sub,List.length_cons]
    rw [ih]; cases z <;> simp

theorem monotone_win (u v : List ℝ) (x y : ℝ) (k : ℕ) (h : x ≤ y)
    (hx : ((chooseBest (u ++ x::v) k).drop u.length).headD false = true) :
    ((chooseBest (u ++ y::v) k).drop u.length).headD false = true := by
  rcases h.eq_or_lt with rfl|lt
  · exact hx
  by_contra! hy
  let X := u ++ x::v
  let Y := u ++ y::v
  have a := switch u v x y (chooseBest X k)
  have b := switch u v x y (chooseBest Y k)
  rw [if_pos hx] at a
  rw [if_neg hy] at b
  linarith only [a,b,(winner X k).2,(winner Y k).2,lt,
    capBound X _ k (winner Y k).1,capBound Y _ k (winner X k).1]

theorem stable_win (D : List Buyer) (k : ℕ) (u : List ℝ) :
    Stable D (fun xs => (chooseBest (u ++ types D xs) k).drop u.length) := by
  induction D generalizing u with
  | nil => trivial
  | cons d D ih =>
    rw [Stable]
    constructor
    · intro xs x _ y _ h
      exact monotone_win u (types D xs) _ _ _ h
    · intro x
      have e : tailOf (fun xs => (chooseBest (u ++ types (d::D) xs) k).drop u.length) x =
          fun xs => (chooseBest ((u ++ [d.phi x]) ++ types D xs) k).drop (u ++ [d.phi x]).length := by
        funext xs; simp [tailOf,types]
      rw [e]; exact ih _

def feasible (k : ℕ) (A : Alloc) := ∀ xs, (A xs).count true ≤ k
def myerson (D : List Buyer) (k : ℕ) := opt (scores D) k

theorem auction (D : List Buyer) (k : ℕ) :
    (∀ A P, feasible k A → Truth false D A P → revenue D P ≤ myerson D k) ∧
    (∃ A P, feasible k A ∧ Truth false D A P ∧ revenue D P = myerson D k) := by
  unfold myerson opt
  rw [change_vars]
  constructor
  · intro A P hf ht
    exact (payment_rule _ _ _ _ ht).1.trans (joint_mono _ fun xs => capBound _ _ _ (hf xs))
  · let A : Alloc := fun xs => chooseBest (types D xs) k
    have hs : Stable D A := by simpa [A] using stable_win D k []
    obtain ⟨P,hp⟩ := realize D A hs
    have weak (L : List Buyer) (F : Alloc) (G : Pay) (h : Truth true L F G) :
        Truth false L F G := by
      induction L generalizing F G with
      | nil => trivial
      | cons _ _ ih =>
        rw [Truth] at *
        exact ⟨fun xs => ⟨(h.1 xs).1,by simp⟩,fun x => ih _ _ (h.2 x)⟩
    refine ⟨A,P,fun xs => (winner _ k).1,weak _ _ _ hp,?_⟩
    rw [(payment_rule _ _ _ _ hp).2 rfl]
    unfold value A
    simp only [fun xs => (winner xs k).2]

theorem revenue_half (D : List Buyer) :
    myerson D 1 / 2 ≤ online 1 (myerson D 1 / 2) 1 (scores D) :=
  half _ _ ⟨zero_le_one,le_rfl⟩ rfl

theorem revenue_multi (D : List Buyer) (k : ℕ) (hk : 2 ≤ k) :
    ∃ t b : ℝ, 0 ≤ t ∧ b ∈ Set.Icc (0:ℝ) 1 ∧
      ∀ E, D.Perm E → rate D.length k * myerson E k ≤ online k t b (scores E) := by
  obtain ⟨t,b,ht,hb,h⟩ := multi k hk (scores D)
  refine ⟨t,b,ht,hb,fun E he => ?_⟩
  simpa [scores,myerson] using h (scores E) (he.map Buyer.law)
end
end Posted
