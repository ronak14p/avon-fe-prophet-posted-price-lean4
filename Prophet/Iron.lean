import Prophet.Base
namespace Posted
noncomputable section
open Finset

structure Buyer extends Law where
  full : ∀ x ∈ supp, 0 < w x
  val : ∀ x ∈ supp, 0 ≤ x

namespace Buyer
variable (d : Buyer)
theorem ne : d.supp.Nonempty := by
  by_contra! h
  have e := d.mass
  rw [h,sum_empty] at e
  norm_num at e

def stop := d.supp.max' d.ne + 1
def menu := insert d.stop d.supp
def buy (p x : ℝ) : ℝ := if p ≤ x then 1 else 0
def demand (p : ℝ) := avg d.toLaw (buy p)
def margin (t p : ℝ) := (p-t)*d.demand p
def slope (p r : ℝ) := (p*d.demand p-r*d.demand r)/(d.demand p-d.demand r)

theorem below {x : ℝ} (hx : x ∈ d.supp) : x < d.stop :=
  lt_of_le_of_lt (le_max' _ _ hx) (by unfold stop; linarith)

theorem decreasing {p r : ℝ} (hp : p ∈ d.menu) (h : p < r) (hr : r ∈ d.menu) :
    d.demand r < d.demand p := by
  have he : p ∈ d.supp := by
    rcases mem_insert.mp hp with e|e
    · rcases mem_insert.mp hr with f|f
      · linarith
      · linarith [d.below f]
    · exact e
  apply sum_lt_sum
  · intro x hx
    apply mul_le_mul_of_nonneg_left _ (d.pos _ hx)
    unfold buy; split_ifs <;> first | norm_num1; done | linarith
  · refine ⟨p, he, ?_⟩
    simpa [buy,not_le.mpr h] using d.full p he

theorem cross {p r : ℝ} (hp : p ∈ d.menu) (hr : r ∈ d.menu) (h : p < r) (t : ℝ) :
    d.margin t p - d.margin t r = (d.slope p r - t)*(d.demand p-d.demand r) := by
  unfold margin slope
  rw [sub_mul (_ / _) t, div_mul_cancel₀ _ (sub_pos.mpr (d.decreasing hp h hr)).ne']
  ring

def Cuts (x v : ℝ) : Prop :=
  (∃ p ∈ d.menu, p ≤ x ∧ ∀ r ∈ d.menu, x < r → v ≤ d.slope p r) ∧
  (∀ p ∈ d.menu, p ≤ x → ∃ r ∈ d.menu, x < r ∧ d.slope p r ≤ v)

theorem cut_exists {x : ℝ} (hx : x ∈ d.supp) : ∃ v, d.Cuts x v := by
  let U := d.menu.filter (x < ·)
  have hn : U.Nonempty := ⟨_,mem_filter.mpr ⟨mem_insert_self _ _,d.below hx⟩⟩
  have h (p : ℝ) := exists_min_image U (d.slope p) hn
  choose r hr hm using h
  obtain ⟨p,hp,he⟩ := exists_max_image (d.menu.filter (· ≤ x)) (fun p => d.slope p (r p))
    ⟨x,mem_filter.mpr ⟨mem_insert_of_mem hx,le_rfl⟩⟩
  refine ⟨_,⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2,fun y hy hy' =>
    hm p y (mem_filter.mpr ⟨hy,hy'⟩)⟩,?_⟩
  intro z hz hz'
  exact ⟨_,(mem_filter.mp (hr z)).1,(mem_filter.mp (hr z)).2,he z (mem_filter.mpr ⟨hz,hz'⟩)⟩

def phi (x : ℝ) := if h : x ∈ d.supp then (d.cut_exists h).choose else 0

theorem cuts {x : ℝ} (hx : x ∈ d.supp) : d.Cuts x (d.phi x) := by
  rw [phi,dif_pos hx]; exact (d.cut_exists hx).choose_spec

theorem monotone {x y : ℝ} (hx : x ∈ d.supp) (hy : y ∈ d.supp) (h : x ≤ y) :
    d.phi x ≤ d.phi y := by
  obtain ⟨p,hp,px,g⟩ := (d.cuts hx).1
  obtain ⟨r,hr,yr,f⟩ := (d.cuts hy).2 p hp (px.trans h)
  exact (g r hr (h.trans_lt yr)).trans f

def Optimal (t p : ℝ) := p ∈ d.menu ∧ ∀ r ∈ d.menu, d.margin t r ≤ d.margin t p

theorem thresholds (t : ℝ) (weak : Bool) :
    ∃ p, d.Optimal t p ∧ ∀ x ∈ d.supp, (p ≤ x ↔ if weak then t ≤ d.phi x else t < d.phi x) := by
  obtain ⟨z,hz,hmax⟩ := exists_max_image d.menu (d.margin t) ⟨_,mem_insert_self _ _⟩
  let S := d.menu.filter fun p => d.margin t z ≤ d.margin t p
  have hn : S.Nonempty := ⟨z,mem_filter.mpr ⟨hz,le_rfl⟩⟩
  let p := if weak then S.min' hn else S.max' hn
  have hp : p ∈ S := by unfold p; split; exact min'_mem _ _; exact max'_mem _ _
  obtain ⟨pm,ph⟩ := mem_filter.mp hp
  have opt : d.Optimal t p := ⟨pm,fun r hr => (hmax r hr).trans ph⟩
  refine ⟨p,opt,fun x hx => ⟨?_,?_⟩⟩
  · intro px
    obtain ⟨r,hr,xr,sr⟩ := (d.cuts hx).2 p pm px
    have e := d.cross pm hr (px.trans_lt xr) t
    have g := sub_pos.mpr (d.decreasing pm (px.trans_lt xr) hr)
    have a := opt.2 r hr
    have l : t ≤ d.slope p r := by
      by_contra! h; linarith [mul_neg_of_neg_of_pos (sub_neg.mpr h) g]
    split
    · exact l.trans sr
    · rename_i nw
      by_contra! h
      have he : d.slope p r = t := le_antisymm (sr.trans h) l
      rw [he,sub_self,zero_mul] at e
      have hr' : r ∈ S := mem_filter.mpr ⟨hr,by linarith⟩
      have rp : r ≤ p := by simp only [p,if_neg nw]; exact le_max' S r hr'
      linarith
  · intro lt
    by_contra! xp
    obtain ⟨r,hr,rx,sr⟩ := (d.cuts hx).1
    have h := sr p pm xp
    have e := d.cross hr pm (rx.trans_lt xp) t
    have g := sub_pos.mpr (d.decreasing hr (rx.trans_lt xp) pm)
    have a := opt.2 r hr
    have l : d.slope r p ≤ t := by
      by_contra! he; linarith [mul_pos (sub_pos.mpr he) g]
    split at lt
    · rename_i w
      have he : d.slope r p = t := le_antisymm l (lt.trans h)
      rw [he,sub_self,zero_mul] at e
      have hr' : r ∈ S := mem_filter.mpr ⟨hr,by linarith⟩
      have pr : p ≤ r := by simp only [p,if_pos w]; exact min'_le S r hr'
      linarith
    · linarith

def Money (p : ℝ) := p * d.demand p
def virtual (p : ℝ) := avg d.toLaw fun x => buy p x * d.phi x

theorem same_price {p r : ℝ} (hp : p ∈ d.menu) (hr : r ∈ d.menu)
    (h : ∀ x ∈ d.supp, p ≤ x ↔ r ≤ x) : p = r := by
  have eq : d.demand p = d.demand r := by
    apply sum_congr rfl; intro x hx; simp only [buy,h x hx]
  rcases lt_trichotomy p r with l|l|l
  · exact ((d.decreasing hp l hr).ne eq.symm).elim
  · exact l
  · exact ((d.decreasing hr l hp).ne eq).elim

theorem call (t p : ℝ) (ho : d.Optimal t p) :
    d.margin t p = avg d.toLaw (fun x => max (d.phi x-t) 0) := by
  suffices ∀ S : Finset ℝ, ∀ v r, d.Optimal v r →
      S = d.supp.filter (fun x => v < d.phi x) →
      d.margin v r = avg d.toLaw (fun x => max (d.phi x-v) 0) from this _ t p ho rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro v r hr hs
    obtain ⟨z,hz,ez⟩ := d.thresholds v false
    simp only [Bool.false_eq_true,if_false] at ez
    have er := le_antisymm (hz.2 r hr.1) (hr.2 z hz.1)
    rw [er]
    by_cases ne : S.Nonempty
    · obtain ⟨y,hy,hm⟩ := exists_min_image S d.phi ne
      have hy' := (mem_filter.mp (hs ▸ hy : y ∈ d.supp.filter (fun x => v < d.phi x))).2
      obtain ⟨u,hu,eu⟩ := d.thresholds (d.phi y) true
      simp only [if_true] at eu
      have eq : z = u := d.same_price hz.1 hu.1 fun x hx => by
        rw [ez x hx,eu x hx]
        exact ⟨fun g => hm x (hs.symm ▸ mem_filter.mpr ⟨hx,g⟩),fun g => hy'.trans_le g⟩
      subst u
      have ss : d.supp.filter (fun x => d.phi y < d.phi x) ⊂ S := by
        rw [hs]
        refine (ssubset_iff_of_subset ?_).mpr ⟨y,hs ▸ hy,by simp⟩
        intro x hx
        obtain ⟨h,g⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨h,hy'.trans g⟩
      have e := ih _ ss (d.phi y) z hu rfl
      have id : d.margin v z = d.margin (d.phi y) z + (d.phi y-v)*d.demand z := by
        unfold margin; ring
      rw [id,e]
      unfold demand avg
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      dsimp only [buy]
      split
      · rename_i h
        have g := (eu x hx).mp h
        rw [max_eq_left (sub_nonneg.mpr g),max_eq_left (sub_nonneg.mpr (hy'.le.trans g))]
        ring
      · rename_i h
        have g := le_of_not_gt (fun a => h ((ez x hx).mpr a))
        rw [max_eq_right (sub_nonpos.mpr (g.trans hy'.le)),max_eq_right (sub_nonpos.mpr g)]
        ring
    · have e (x : ℝ) (hx : x ∈ d.supp) : d.phi x ≤ v := le_of_not_gt fun h =>
        ne ⟨x,hs.symm ▸ mem_filter.mpr ⟨hx,h⟩⟩
      have zero : d.demand z = 0 := by
        apply sum_eq_zero; intro x hx
        simp [buy,ez x hx,not_lt.mpr (e x hx)]
      rw [margin,zero,mul_zero]
      symm; apply sum_eq_zero; intro x hx
      simp [max_eq_right (sub_nonpos.mpr (e x hx))]

theorem frontier (t : ℝ) (weak : Bool) :
    ∃ p, p ∈ d.menu ∧ (∀ x ∈ d.supp, p ≤ x ↔ if weak then t ≤ d.phi x else t < d.phi x) ∧
      d.Money p = d.virtual p := by
  obtain ⟨p,hp,h⟩ := d.thresholds t weak
  refine ⟨p,hp.1,h,?_⟩
  have e := d.call t p hp
  have f : d.virtual p = avg d.toLaw (fun x => max (d.phi x-t) 0) + t*d.demand p := by
    unfold virtual demand avg
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have g := h x hx
    dsimp only [buy]
    split
    · rename_i l
      have z := g.mp l
      have ge : t ≤ d.phi x := by split at z <;> linarith
      rw [max_eq_left (sub_nonneg.mpr ge)]; ring
    · rename_i l
      have ge : d.phi x ≤ t := le_of_not_gt fun lt => l (g.mpr (by split <;> linarith))
      rw [max_eq_right (sub_nonpos.mpr ge)]; ring
  rw [f,← e]; unfold Money margin; ring

theorem ceiling (p : ℝ) (hp : p ∈ d.supp) : d.Money p ≤ d.virtual p := by
  obtain ⟨z,hz,_⟩ := d.thresholds (d.phi p) true
  have h := (hz.2 p (mem_insert_of_mem hp)).trans_eq (d.call _ _ hz)
  have e : avg d.toLaw (fun x => max (d.phi x-d.phi p) 0) =
      d.virtual p - d.phi p*d.demand p := by
    unfold virtual demand avg
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro x hx
    dsimp only [buy]
    split
    · rename_i l; rw [max_eq_left (sub_nonneg.mpr (d.monotone hp hx l))]; ring
    · rename_i l; rw [max_eq_right (sub_nonpos.mpr (d.monotone hx hp (le_of_not_ge l)))]; ring
  rw [e,margin] at h; unfold Money; linarith

end Buyer
end
end Posted
