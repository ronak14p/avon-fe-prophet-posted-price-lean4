import Prophet.Moments
namespace Posted
noncomputable section
open Finset

def gap (k : ℕ) (L : List Law) (t b : ℝ) := m k t b L - k*a k t b L

theorem gap_cont (k : ℕ) (L : List Law) (t : ℝ) : Continuous (gap k L t) := by
  have h (d : Law) : Continuous (fun b => q t b d) := by
    apply continuous_finsetSum
    intro x _
    apply Continuous.mul continuous_const
    unfold gate
    by_cases e : x = t
    · simp [e,continuous_id']
    · simp [e,continuous_const]
  have w (f : ℕ → ℝ) : Continuous (fun b => walk k t b L f) := by
    induction L generalizing f with
    | nil => exact continuous_const
    | cons d ds ih =>
      simp only [walk]
      exact ((continuous_const.sub (h d)).mul (ih _)).add ((h d).mul (ih _))
  exact (w _).sub (continuous_const.mul (w _))

def atoms : List Law → Finset ℝ
  | [] => ∅
  | d::L => d.supp ∪ atoms L

theorem gate_same (k : ℕ) (L : List Law) (t b v c : ℝ)
    (h : ∀ x ∈ atoms L, gate t b x = gate v c x) :
    gap k L t b = gap k L v c := by
  have w (f : ℕ → ℝ) : walk k t b L f = walk k v c L f := by
    induction L generalizing f with
    | nil => rfl
    | cons d ds ih =>
      have e : q t b d = q v c d := sum_congr rfl fun x hx => by
        rw [h x (mem_union_left _ hx)]
      have g := ih (fun x hx => h x (mem_union_right _ hx))
      rw [walk,walk,e,g,g]
  unfold gap m a; rw [w,w]

theorem empty_gap (k : ℕ) (L : List Law) (t : ℝ)
    (h : ∀ x ∈ atoms L, x ≤ t) : gap k L t 0 ≤ 0 := by
  have w (f : ℕ → ℝ) : walk k t 0 L f = f 0 := by
    induction L generalizing f with
    | nil => rfl
    | cons d ds ih =>
      have e : q t 0 d = 0 := by
        apply sum_eq_zero
        intro x hx
        have h' := h x (mem_union_left _ hx)
        simp [gate,not_lt.mpr h']
      rw [walk,e,ih (fun x hx => h x (mem_union_right _ hx))]; ring
  unfold gap m a; rw [w,w]; unfold room; split <;> simp

theorem select_price (k : ℕ) (L : List Law) :
    ∃ t b : ℝ, 0 ≤ t ∧ b ∈ Set.Icc (0:ℝ) 1 ∧ gap k L t b ≤ 0 ∧ (t = 0 ∨ gap k L t b = 0) := by
  by_cases h : gap k L 0 0 ≤ 0
  · exact ⟨0,0,le_rfl,⟨le_rfl,zero_le_one⟩,h,Or.inl rfl⟩
  let S := (atoms L).filter fun x => 0 < x ∧ gap k L x 0 ≤ 0
  have ne : S.Nonempty := by
    by_cases hp : ∃ x ∈ atoms L, 0 < x
    · obtain ⟨x,hx,hx'⟩ := hp
      have hn : (atoms L).Nonempty := ⟨x,hx⟩
      exact ⟨_,mem_filter.mpr ⟨max'_mem _ hn,lt_of_lt_of_le hx' (le_max' _ _ hx),
        empty_gap k L _ fun y hy => le_max' _ _ hy⟩⟩
    · exact (h (empty_gap k L 0 fun x hx => le_of_not_gt fun g => hp ⟨x,hx,g⟩)).elim
  let t := S.min' ne
  obtain ⟨_,ht,ht'⟩ := mem_filter.mp (min'_mem S ne)
  let T := (insert (0:ℝ) (atoms L)).filter (· < t)
  have nt : T.Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,ht⟩⟩
  let v := T.max' nt
  have hv : 0 ≤ v := le_max' T 0 (mem_filter.mpr ⟨mem_insert_self _ _,ht⟩)
  have vt : v < t := (mem_filter.mp (max'_mem T nt)).2
  have vp : ¬gap k L v 0 ≤ 0 := by
    intro he
    rcases hv.eq_or_lt with e|e
    · exact h (e.symm ▸ he)
    have hv' := mem_insert.mp (mem_filter.mp (max'_mem T nt)).1
    have vs : v ∈ S := mem_filter.mpr ⟨hv'.resolve_left (Ne.symm e.ne),e,he⟩
    exact (not_le.mpr vt) (min'_le S v vs)
  have eq : gap k L v 0 = gap k L t 1 := by
    apply gate_same
    intro x hx
    by_cases e : x < t
    · have xv : x ≤ v := le_max' T x (mem_filter.mpr ⟨mem_insert_of_mem hx,e⟩)
      simp [gate,not_lt.mpr xv,e.ne,not_lt.mpr e.le]
    · have vx : v < x := lt_of_lt_of_le vt (le_of_not_gt e)
      unfold gate; split_ifs <;> first | rfl | linarith | exact (by rename_i h₁ h₂ h₃; exact (h₂ (le_antisymm (le_of_not_gt h₃) (le_of_not_gt e))).elim)
  rw [eq] at vp
  obtain ⟨b,hb,eb⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    (gap_cont k L t).continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨ht',le_of_not_ge vp⟩)
  exact ⟨t,b,ht.le,hb,eb.le,Or.inr eb⟩

def rate (n k : ℝ) := 1/2 + (n*(k-2)+k)/(6*n*k+12*n+2*k)

theorem rate_gt {n k : ℝ} (hn : 0 ≤ n) (hk : 2 ≤ k) : 1/2 < rate n k := by
  have h : 0 < k := by linarith
  have e : 0 ≤ k-2 := by linarith
  unfold rate; exact lt_add_of_pos_right _ (by positivity)

theorem cubic_alg {n k x u y : ℝ} (hn : 0 ≤ n) (hk : 0 < k)
    (hu : u ≤ 1) (hl : k*(1-u) ≤ x) (hg : x ≤ k*u)
    (h₁ : (1-u)*(k-x)^2 ≤ u*(y-x^2)) (h₂ : n*(y-x^2) ≤ n*x-x^2) :
    n*k*(1-u)^3 ≤ u^2*(n-k*(1-u)) := by
  have ha : 1/2 ≤ u := by
    apply le_of_mul_le_mul_left _ hk; linarith
  have hu' : 0 ≤ u := by linarith
  have hx : 0 ≤ x := le_trans (by exact mul_nonneg hk.le (by linarith)) hl
  have he : 0 ≤ n-x := by
    by_contra! h
    have hy : 0 ≤ y-x^2 := by
      apply nonneg_of_mul_nonneg_right _ (show 0 < u by linarith)
      exact le_trans (mul_nonneg (by linarith) (sq_nonneg _)) h₁
    linarith [mul_neg_of_pos_of_neg (show 0 < x by linarith) h, mul_nonneg hn hy]
  have hs : (k*(1-u))^2 ≤ (k-x)^2 := by
    nlinarith [mul_nonneg hk.le (show 0 ≤ 1-u by linarith)]
  have hm := mul_le_mul hg (show n-x ≤ n-k*(1-u) by linarith) he (mul_nonneg hk.le hu')
  apply le_of_mul_le_mul_left _ hk
  linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hn (show 0 ≤ 1-u by linarith)),
    mul_le_mul_of_nonneg_left h₁ hn,mul_le_mul_of_nonneg_left h₂ hu',
    mul_le_mul_of_nonneg_left hm hu']

theorem cubic (k : ℕ) (hk : 0 < k) (t : ℝ) {b : ℝ} (L : List Law)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hg : gap k L t b ≤ 0) :
    1/2 ≤ a k t b L ∧
    L.length*(k:ℝ)*(1-a k t b L)^3 ≤ (a k t b L)^2*(L.length-k*(1-a k t b L)) := by
  have hl := (mean_range k t L hb).1
  unfold gap at hg
  have ha : 1/2 ≤ a k t b L := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by positivity); linarith
  exact ⟨ha, cubic_alg (by positivity) (by positivity) (a_range k t L hb).2 hl
    (sub_nonpos.mp hg) (lower k t L hb (by linarith)) (variance k t L hb)⟩

theorem rate_bound {n k u : ℝ} (hn : 0 ≤ n) (hk : 0 < k) (hl : 1/2 ≤ u) (hu : u ≤ 1)
    (hc : n*k*(1-u)^3 ≤ u^2*(n-k*(1-u))) : rate n k ≤ u := by
  unfold rate
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  have h1 : 1/8 - 3/4*(u-1/2) ≤ (1-u)^3 := by
    linarith [mul_nonneg (sq_nonneg (u-1/2)) (show 0 ≤ 2-u by linarith)]
  have h2 : u^2 ≤ 1/4 + 3/2*(u-1/2) := by nlinarith
  have h3 : (1-u)/4 ≤ u^2*(1-u) := by
    linarith [mul_le_mul_of_nonneg_right (show 1/4 ≤ u^2 by nlinarith) (show 0 ≤ 1-u by linarith)]
  linarith only [hc,mul_le_mul_of_nonneg_left h1 (mul_nonneg hn hk.le),
    mul_le_mul_of_nonneg_left h2 hn,mul_le_mul_of_nonneg_left h3 hk.le]

theorem priced (k : ℕ) (t : ℝ) {b : ℝ} (L : List Law) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (hz : t = 0 ∨ gap k L t b = 0) :
    a k t b L * opt L k ≤ online k t b L := by
  rcases hz with h|h
  · subst t
    rw [decomposition]
    linarith [mul_le_mul_of_nonneg_left (dual (le_refl (0:ℝ)) L k) (a_range k 0 L hb).1,
      rent_bound k 0 L hb]
  · unfold gap at h
    exact guarantee k t L hb ht (a_range k t L hb).1 (by linarith) le_rfl

theorem multi (k : ℕ) (hk : 2 ≤ k) (L : List Law) :
    ∃ t b : ℝ, 0 ≤ t ∧ b ∈ Set.Icc (0:ℝ) 1 ∧
      ∀ M, L.Perm M → rate L.length k * opt M k ≤ online k t b M := by
  obtain ⟨t,b,ht,hb,hg,hz⟩ := select_price k L
  obtain ⟨hl,hc⟩ := cubic k (by omega) t L hb hg
  have hu := rate_bound (by positivity) (by positivity) hl (a_range k t L hb).2 hc
  refine ⟨t,b,ht,hb,fun M h => ?_⟩
  have hm : m k t b L = m k t b M := walk_perm k t L h _
  have ha : a k t b L = a k t b M := walk_perm k t L h _
  unfold gap at hz
  rw [hm,ha] at hz
  rw [ha] at hu
  exact (mul_le_mul_of_nonneg_right hu (opt_pos M k)).trans (priced k t M hb ht hz)

end
end Posted
