import Prophet.Sharp
namespace Posted
noncomputable section

structure Quote where
  d : Buyer
  low : ℝ
  high : ℝ

def sale (b : ℝ) (c : Quote) := b*c.d.demand c.low + (1-b)*c.d.demand c.high
def cash (b : ℝ) (c : Quote) := b*c.d.Money c.low + (1-b)*c.d.Money c.high

def countSales (k : ℕ) (b : ℝ) : List Quote → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | c::C, f => (1-sale b c)*countSales k b C f +
    sale b c*countSales k b C (fun j => f (step k j))

def receipts (k : ℕ) (b : ℝ) : List Quote → ℝ
  | [] => 0
  | c::C => receipts k b C + countSales k b C (room k)*cash b c

def valid (t b : ℝ) (c : Quote) := Offer c.d t b c.low c.high

theorem quote_exists (D : List Buyer) (t b : ℝ) :
    ∃ C : List Quote, C.map Quote.d = D ∧ ∀ c ∈ C, valid t b c := by
  induction D with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons d D ih =>
    obtain ⟨C,rfl,h⟩ := ih
    obtain ⟨p,r,hp⟩ := implement d t b
    refine ⟨⟨d,p,r⟩::C,rfl,fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl|e
    · exact hp
    · exact h c e

theorem cash_identity (C : List Quote) (k : ℕ) (t b : ℝ) (h : ∀ c ∈ C, valid t b c) :
    receipts k b C = online k t b (scores (C.map Quote.d)) ∧
    ∀ f, countSales k b C f = walk k t b (scores (C.map Quote.d)) f := by
  induction C with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons c C ih =>
    obtain ⟨hr,hw⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hv := h c (by simp)
    have e : cash b c = earn t b c.d.law := hv.2.2.2.1
    have q' : sale b c = q t b c.d.law := hv.2.2.2.2
    constructor
    · rw [receipts,hr,hw,e]; rfl
    · intro f; rw [countSales,hw,hw,q']; rfl

theorem cash_multi (D : List Buyer) (k : ℕ) (hk : 2 ≤ k) :
    ∃ (t b : ℝ) (C : List Quote), 0 ≤ t ∧ b ∈ Set.Icc (0:ℝ) 1 ∧ C.map Quote.d = D ∧
      (∀ c ∈ C, valid t b c) ∧
      ∀ B, C.Perm B → rate D.length k * myerson D k ≤ receipts k b B := by
  obtain ⟨t,b,ht,hb,g⟩ := revenue_multi D k hk
  obtain ⟨C,rfl,h⟩ := quote_exists D t b
  refine ⟨t,b,C,ht,hb,rfl,h,fun B he => ?_⟩
  have e := he.map Quote.d
  have l : myerson (C.map Quote.d) k = myerson (B.map Quote.d) k :=
    opt_perm (e.map Buyer.law) _
  rw [(cash_identity B k t b fun c hc => h c (he.mem_iff.mpr hc)).1,l]
  exact g _ e

theorem cash_half (D : List Buyer) :
    ∃ C : List Quote, C.map Quote.d = D ∧
      (∀ c ∈ C, valid (myerson D 1/2) 1 c) ∧
      ∀ B, C.Perm B → myerson D 1/2 ≤ receipts 1 1 B := by
  obtain ⟨C,rfl,h⟩ := quote_exists D (myerson D 1/2) 1
  refine ⟨C,rfl,h,fun B he => ?_⟩
  rw [(cash_identity B 1 (myerson (C.map Quote.d) 1/2) 1 fun c hc =>
    h c (he.mem_iff.mpr hc)).1]
  exact order_half _ ⟨zero_le_one,le_rfl⟩ ((he.map Quote.d).map Buyer.law)

namespace Buyer
open Finset

theorem stop_zero (d : Buyer) : d.demand d.stop = 0 := by
  apply sum_eq_zero; intro x hx; simp [buy,not_le.mpr (d.below hx)]

theorem score_le (d : Buyer) {x : ℝ} (hx : x ∈ d.supp) : d.phi x ≤ x := by
  obtain ⟨p,hp,px,g⟩ := (d.cuts hx).1
  have pm : d.stop ∈ d.menu := mem_insert_self _ _
  have e := g _ pm (d.below hx)
  have h := d.decreasing hp (px.trans_lt (d.below hx)) pm
  rw [stop_zero] at h
  unfold slope at e
  rw [stop_zero,mul_zero,sub_zero,sub_zero,mul_div_cancel_right₀ _ h.ne'] at e
  exact e.trans px

theorem top_score (d : Buyer) {x : ℝ} (hx : x ∈ d.supp) (ht : ∀ y ∈ d.supp, y ≤ x) :
    d.phi x = x := by
  apply le_antisymm (d.score_le hx)
  have xm : x ∈ d.menu := mem_insert_of_mem hx
  obtain ⟨r,hr,xr,g⟩ := (d.cuts hx).2 x xm le_rfl
  have h := d.decreasing xm xr hr
  rcases mem_insert.mp hr with rfl|l
  · rw [stop_zero] at h
    unfold slope at g
    rw [stop_zero,mul_zero,sub_zero,sub_zero,mul_div_cancel_right₀ _ h.ne'] at g
    exact g
  · exact ((not_le.mpr xr) (ht _ l)).elim

end Buyer

def certain : Buyer where
  toLaw := sure
  full := by simp [sure]
  val := by simp [sure]

def lottery (p : ℝ) (hp : 0 < p) (hu : p < 1) : Buyer where
  toLaw := rare p hp hu
  full := by intro x _; unfold rare; dsimp; split <;> linarith
  val := by simp [rare,hp.le]

theorem revenue_witness (p : ℝ) (hp : 0 < p) (hu : p < 1) :
    myerson [lottery p hp hu,certain] 1 = 2-p ∧
    online 1 1 1 (scores [lottery p hp hu,certain]) = 1 ∧
    ∀ t b, b ∈ Set.Icc (0:ℝ) 1 →
      online 1 t b (scores [lottery p hp hu,certain]) ≤ 1 := by
  let d := lottery p hp hu
  have e : 1 < 1/p := (lt_div_iff₀ hp).mpr (by linarith)
  have g : 0 < 1/p := by positivity
  have c : certain.phi 1 = 1 :=
    certain.top_score (by simp [certain,sure]) (by simp [certain,sure])
  have h : d.phi (1/p) = 1/p :=
    d.top_score (by simp [d,lottery,rare]) (by
      intro x hx; simp [d,lottery,rare] at hx
      rcases hx with rfl|rfl <;> first | linarith | simp)
  have l : d.phi 0 ≤ 0 := d.score_le (by simp [d,lottery,rare])
  have hd (f : ℝ → ℝ) : avg d.law f = (1-p)*f (d.phi 0) + p*f (1/p) := by
    rw [push]
    change avg (rare p hp hu) _ = _
    unfold avg rare; rw [Finset.sum_pair g.ne]; dsimp only
    rw [h]; simp [hp.ne']
  have hc (f : ℝ → ℝ) : avg certain.law f = f 1 := by
    rw [push]; change avg sure _ = _
    simp [avg,sure,c]
  have w (t b : ℝ) : online 1 t b [d.law,certain.law] = gate t b 1 +
      (1-gate t b 1)*((1-p)*(gate t b (d.phi 0)*d.phi 0)+p*(gate t b (1/p)*(1/p))) := by
    simp only [online,tally,a,walk,earn,q,hd,hc]
    simp [room,step]
  change opt [d.law,certain.law] 1 = 2-p ∧ online 1 1 1 [d.law,certain.law] = 1 ∧
    ∀ t b, b ∈ Set.Icc (0:ℝ) 1 → online 1 t b [d.law,certain.law] ≤ 1
  constructor
  · simp only [opt,joint,hd,hc,best,add_zero,max_eq_right (show (0:ℝ) ≤ 1 by norm_num),
      max_eq_left (l.trans zero_le_one),max_eq_right e.le]
    field_simp; ring
  constructor
  · rw [w]; simp [gate]
  · intro t b hb
    have u (x : ℝ) : gate t b x ∈ Set.Icc (0:ℝ) 1 := by
      unfold gate; split_ifs <;> constructor <;> linarith [hb.1,hb.2]
    rw [w]
    have neg := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.le)
      (mul_nonpos_of_nonneg_of_nonpos (u (d.phi 0)).1 l)
    have high : p*(gate t b (1/p)*(1/p)) = gate t b (1/p) := by field_simp
    rw [high]
    linarith [mul_le_mul_of_nonneg_left (add_le_add neg (u (1/p)).2)
      (sub_nonneg.mpr (u 1).2)]

end
end Posted
