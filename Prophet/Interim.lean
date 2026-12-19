import Prophet.Auction
namespace Posted
noncomputable section
open Finset Buyer

def Bic (d : Buyer) (u p : ℝ → ℝ) :=
  ∀ x ∈ d.supp, 0 ≤ u x ∧ p x ≤ x*u x ∧
    ∀ y ∈ d.supp, x*u y - p y ≤ x*u x - p x

def Down (d : Buyer) (a r : ℝ → ℝ) :=
  ∀ x ∈ d.supp, 0 ≤ a x ∧ r x ≤ x*a x ∧
    ∀ y ∈ d.supp, y ≤ x → a y ≤ a x ∧ x*a y - r y ≤ x*a x - r x

theorem interim (d : Buyer) (u p : ℝ → ℝ) (h : Bic d u p) :
    avg d.toLaw p ≤ avg d.toLaw (fun x => d.phi x * u x) := by
  suffices ∀ S : Finset ℝ, ∀ a r, Down d a r →
      S = d.supp.filter (fun x => 0 < a x) →
      avg d.toLaw r ≤ avg d.toLaw (fun x => d.phi x*a x) from this _ u p (by
        intro x hx
        refine ⟨(h x hx).1,(h x hx).2.1,fun y hy l => ⟨?_,(h x hx).2.2 y hy⟩⟩
        rcases l.eq_or_lt with e|e
        · rw [e]
        · apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
          linarith [(h x hx).2.2 y hy,(h y hy).2.2 x hx]) rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a r hr hs
    have mono {x y : ℝ} (hx : x ∈ d.supp) (hy : y ∈ d.supp) (xy : x ≤ y) : a x ≤ a y := by
      exact ((hr y hy).2.2 x hx xy).1
    by_cases hn : S.Nonempty
    · let z := S.min' hn
      obtain ⟨hz,hz'⟩ := mem_filter.mp (show z ∈ d.supp.filter (fun x => 0 < a x) from
        hs ▸ min'_mem S hn)
      have low (x : ℝ) (hx : x ∈ d.supp) (l : ¬z ≤ x) : a x = 0 := by
        apply le_antisymm _ (hr x hx).1
        exact le_of_not_gt fun g => l (min'_le S x (hs.symm ▸ mem_filter.mpr ⟨hx,g⟩))
      let A := fun x => a x - a z*buy z x
      let R := fun x => r x - a z*(z*buy z x)
      have ok : Down d A R := by
        intro x hx
        obtain ⟨ax,rx,ic⟩ := hr x hx
        refine ⟨?_,?_,?_⟩
        · unfold A buy; split
          · rename_i g; linarith [mono hz hx g]
          · linarith
        · unfold A R buy; split
          · rename_i g; linarith [(ic z hz g).2,(hr z hz).2.1]
          · linarith
        · intro y hy yx
          obtain ⟨ay,iy⟩ := ic y hy yx
          unfold A R buy
          by_cases g : z ≤ x
          · rw [if_pos g]
            split
            · constructor <;> linarith
            · rename_i l
              have zy := ((hr z hz).2.2 y hy (le_of_not_ge l)).2
              rw [low y hy l] at zy ⊢
              constructor <;> linarith [(ic z hz g).1,(ic z hz g).2]
          · rw [if_neg g,if_neg (show ¬z ≤ y from fun l => g (l.trans yx))]
            constructor <;> linarith
      have ss : d.supp.filter (fun x => 0 < A x) ⊂ S := by
        rw [hs]
        refine (ssubset_iff_of_subset ?_).mpr ⟨z,mem_filter.mpr ⟨hz,hz'⟩,by simp [A,buy]⟩
        intro x hx
        obtain ⟨g,e⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨g,?_⟩
        unfold A buy at e; split at e <;> linarith
      have hi := ih _ ss A R ok rfl
      have e : avg d.toLaw R = avg d.toLaw r - a z*d.Money z := by
        unfold R Money demand avg; rw [mul_sum,mul_sum,← sum_sub_distrib]
        apply sum_congr rfl; intros; ring
      have f : avg d.toLaw (fun x => d.phi x*A x) =
          avg d.toLaw (fun x => d.phi x*a x) - a z*d.virtual z := by
        unfold A virtual avg; rw [mul_sum,← sum_sub_distrib]
        apply sum_congr rfl; intros; ring
      linarith [mul_le_mul_of_nonneg_left (d.ceiling z hz) hz'.le]
    · apply avg_mono; intro x hx
      have e := le_of_not_gt (show ¬0 < a x from
        fun g => hn ⟨x,hs.symm ▸ mem_filter.mpr ⟨hx,g⟩⟩)
      have r' := (hr x hx).2.1
      rw [le_antisymm e (hr x hx).1] at r' ⊢; simpa using r'

structure Row where
  d : Buyer
  u : ℝ → ℝ
  p : ℝ → ℝ
  incentive : Bic d u p

def tested (f : Buyer → ℝ → ℝ) : List Buyer → List ℝ → List ℝ
  | [], _ => []
  | d::D, xs => f d (xs.headD 0) :: tested f D xs.tail

-- Interim probabilities are marginals of a feasible lottery, tested by own-type functions.
def Marginals (R : List Row) (k : ℕ) :=
  ∃ (seed : Law) (A : ℝ → Alloc), (∀ z, feasible k (A z)) ∧
    ∀ f : Buyer → ℝ → ℝ,
    (R.map fun i => avg i.d.toLaw (fun x => f i.d x*i.u x)).sum =
    avg seed (fun z => joint (raw (R.map Row.d))
      (fun xs => dot (tested f (R.map Row.d) xs) (A z xs)))

theorem bayes_bound (R : List Row) (k : ℕ) (h : Marginals R k) :
    (R.map fun i => avg i.d.toLaw i.p).sum ≤ myerson (R.map Row.d) k := by
  obtain ⟨seed,A,hf,he⟩ := h
  have hh : (R.map fun i => avg i.d.toLaw i.p).sum ≤
      (R.map fun i => avg i.d.toLaw (fun x => i.d.phi x*i.u x)).sum := by
    clear he
    induction R with
    | nil => exact le_rfl
    | cons i L ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (interim _ _ _ i.incentive) ih
  refine hh.trans ?_
  rw [he Buyer.phi,← avg_const seed (myerson _ _)]
  apply avg_mono; intro z _
  have e (D : List Buyer) (xs : List ℝ) : tested Buyer.phi D xs = types D xs := by
    induction D generalizing xs with
    | nil => rfl
    | cons d D ih => simp only [tested,types,ih]
  unfold myerson opt; rw [change_vars]
  apply joint_mono; intro xs
  rw [e]; exact capBound _ _ _ (hf z xs)
end
end Posted
