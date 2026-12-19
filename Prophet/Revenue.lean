import Prophet.Iron
import Prophet.Balance
namespace Posted
noncomputable section
open Finset Buyer

def Buyer.law (d : Buyer) : Law where
  supp := d.supp.image d.phi
  w := fun y => ∑ x ∈ d.supp with d.phi x = y, d.w x
  pos := fun _ _ => sum_nonneg fun _ hx => d.pos _ (mem_filter.mp hx).1
  mass := (sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem d.phi hx) d.w).trans d.mass

theorem push (d : Buyer) (f : ℝ → ℝ) :
    avg d.law f = avg d.toLaw (fun x => f (d.phi x)) := by
  apply sum_image' (h:=fun x => d.w x * f (d.phi x))
  intro i _
  dsimp only [Buyer.law]
  rw [sum_mul]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

def Offer (d : Buyer) (t b p r : ℝ) :=
  p ∈ d.menu ∧ r ∈ d.menu ∧
  (∀ x ∈ d.supp, (p ≤ x ↔ t ≤ d.phi x) ∧ (r ≤ x ↔ t < d.phi x)) ∧
  b*d.Money p + (1-b)*d.Money r = earn t b d.law ∧
  b*d.demand p + (1-b)*d.demand r = q t b d.law

theorem implement (d : Buyer) (t b : ℝ) : ∃ p r, Offer d t b p r := by
  obtain ⟨p,hp,ep,mp⟩ := d.frontier t true
  obtain ⟨r,hr,er,mr⟩ := d.frontier t false
  simp only [if_true] at ep
  simp only [Bool.false_eq_true,if_false] at er
  have e (x : ℝ) (hx : x ∈ d.supp) :
      b*buy p x + (1-b)*buy r x = gate t b (d.phi x) := by
    simp only [buy,ep x hx,er x hx,gate]
    rcases lt_trichotomy t (d.phi x) with h|h|h
    · simp [h,h.le,h.ne']
    · simp [h]
    · simp [not_le.mpr h,not_lt.mpr h.le,h.ne]
  refine ⟨p,r,hp,hr,fun x hx => ⟨ep x hx,er x hx⟩,?_,?_⟩
  · rw [mp,mr,earn,push]
    unfold virtual avg; rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx; dsimp only; rw [← e x hx]; ring
  · rw [q,push]
    unfold demand avg; rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx; dsimp only; rw [← e x hx]; ring

def IC (d : Buyer) (w : ℝ → Bool) (p : ℝ → ℝ) :=
  ∀ x ∈ d.supp, p x ≤ (if w x then x else 0) ∧
    ∀ y ∈ d.supp, (if w y then x else 0) - p y ≤ (if w x then x else 0) - p x

def net (d : Buyer) (w : ℝ → Bool) := avg d.toLaw fun x => if w x then d.phi x else 0

theorem revenue_le (d : Buyer) (w : ℝ → Bool) (p : ℝ → ℝ) (h : IC d w p) :
    avg d.toLaw p ≤ net d w := by
  let S := d.supp.filter fun x => w x
  by_cases ne : S.Nonempty
  · let y := S.min' ne
    obtain ⟨hy,wy⟩ := mem_filter.mp (min'_mem S ne)
    change w y = true at wy
    have eq (x : ℝ) (hx : x ∈ d.supp) : w x ↔ y ≤ x := by
      refine ⟨fun wx => min'_le _ x (mem_filter.mpr ⟨hx,wx⟩),fun le => ?_⟩
      by_contra! g
      have f := (h x hx).2 y hy
      have a := (h y hy).2 x hx
      simp only [wy,g,if_true,Bool.false_eq_true,if_false] at f a
      have n : y ≠ x := by intro e; rw [← e] at g; simp [show w y = true from wy] at g
      linarith [lt_of_le_of_ne le n]
    have he : d.virtual y = net d w := by
      apply sum_congr rfl; intro x hx; simp [buy,eq x hx,ite_mul]
    rw [← he]
    refine le_trans ?_ (d.ceiling y hy)
    unfold Money demand avg; rw [mul_sum]
    apply sum_le_sum; intro x hx
    have a := (h x hx).1
    have g := (h x hx).2 y hy
    have z := (h y hy).1
    have wy' : w y = true := wy
    have b : p x ≤ y*buy y x := by
      simp only [buy,← eq x hx,wy',if_true] at *
      split <;> rename_i he <;> simp [he] at * <;> linarith
    linarith only [mul_le_mul_of_nonneg_left b (d.pos _ hx)]
  · apply avg_mono
    intro x hx
    have g : ¬w x := fun wx => ne ⟨x,mem_filter.mpr ⟨hx,wx⟩⟩
    simpa [g] using (h x hx).1

theorem critical (d : Buyer) (w : ℝ → Bool)
    (h : ∀ x ∈ d.supp, ∀ y ∈ d.supp, d.phi x ≤ d.phi y → w x → w y) :
    ∃ p, IC d w p ∧ avg d.toLaw p = net d w := by
  let S := d.supp.filter fun x => w x
  by_cases ne : S.Nonempty
  · obtain ⟨x,hx,hm⟩ := exists_min_image S d.phi ne
    obtain ⟨hx',wx⟩ := mem_filter.mp hx
    obtain ⟨z,_,hz,hz'⟩ := d.frontier (d.phi x) true
    simp only [if_true] at hz
    have eq (y : ℝ) (hy : y ∈ d.supp) : w y ↔ z ≤ y :=
      (Iff.intro (fun wy => hm y (mem_filter.mpr ⟨hy,wy⟩)) (fun g => h x hx' y hy g wx)).trans
        (hz y hy).symm
    refine ⟨fun y => z*buy z y,?_,?_⟩
    · intro y hy
      constructor
      · simp only [eq y hy,buy]; split <;> simp; linarith
      · intro r hr
        simp only [eq y hy,eq r hr,buy]
        split_ifs <;> simp <;> linarith
    · have e : d.virtual z = net d w := by
        apply sum_congr rfl; intro y hy; simp [buy,eq y hy,ite_mul]
      rw [← e,← hz']
      unfold Money demand avg; rw [mul_sum]; apply sum_congr rfl; intros; ring
  · have e (x : ℝ) (hx : x ∈ d.supp) : ¬w x := fun wx => ne ⟨x,mem_filter.mpr ⟨hx,wx⟩⟩
    refine ⟨fun _ => 0,fun x hx => ⟨by simp [e x hx],fun y hy => by simp [e x hx,e y hy]⟩,?_⟩
    apply sum_congr rfl; intro x hx; simp [e x hx]

end
end Posted
