import Prophet.Regret
namespace Posted
noncomputable section
open Finset

def sure : Law where
  supp := {1}
  w := fun _ => 1
  pos := by simp
  mass := by simp

def rare (p : ℝ) (hp : 0 < p) (hu : p < 1) : Law where
  supp := {0,1/p}
  w := fun x => if x = 0 then 1-p else p
  pos := by intro x _; split <;> linarith
  mass := by
    have h : 0 < 1/p := by positivity
    rw [sum_pair h.ne]; simp [hp.ne']

theorem witness (p : ℝ) (hp : 0 < p) (hu : p < 1) :
    opt [rare p hp hu,sure] 1 = 2-p ∧
    online 1 1 1 [rare p hp hu,sure] = 1 ∧
    ∀ t b, b ∈ Set.Icc (0:ℝ) 1 → online 1 t b [rare p hp hu,sure] ≤ 1 := by
  have e : 1 < 1/p := (lt_div_iff₀ hp).mpr (by linarith)
  have g : 0 < 1/p := by positivity
  have h (f : ℝ → ℝ) : avg (rare p hp hu) f = (1-p)*f 0 + p*f (1/p) := by
    unfold avg rare; rw [sum_pair g.ne]; simp [hp.ne']
  have c (f : ℝ → ℝ) : avg sure f = f 1 := by simp [avg,sure]
  have id (t b : ℝ) : online 1 t b [rare p hp hu,sure] =
      gate t b 1 + (1-gate t b 1)*gate t b (1/p) := by
    simp only [online,tally,a,walk,earn,q,h,c]
    simp [room,step]
    field_simp
    simp
  constructor
  · simp only [opt,joint,h,c,best,add_zero,max_eq_right (show (0:ℝ) ≤ 1 by norm_num),
      max_eq_left (show (0:ℝ) ≤ 1 by norm_num),max_eq_right e.le]
    field_simp
    ring
  constructor
  · rw [id]; simp [gate]
  · intro t b hb
    rw [id]
    have hu' (x : ℝ) : gate t b x ≤ 1 := by
      unfold gate; split_ifs <;> linarith [hb.2]
    linarith only [mul_nonneg (sub_nonneg.mpr (hu' 1)) (sub_nonneg.mpr (hu' (1/p)))]

theorem sharp {r : ℝ} (hr : 1/2 < r) :
    ∃ L : List Law, L.length = 2 ∧
      ∀ t b, b ∈ Set.Icc (0:ℝ) 1 → online 1 t b L < r*opt L 1 := by
  have h : 0 < r := by linarith
  let p := (r-1/2)/r
  have hp : 0 < p := div_pos (by linarith) h
  have hu : p < 1 := (div_lt_iff₀ h).mpr (by linarith)
  have he : p*r = r-1/2 := div_mul_cancel₀ _ h.ne'
  refine ⟨[rare p hp hu,sure],rfl,fun t b hb => ?_⟩
  obtain ⟨e,_,g⟩ := witness p hp hu
  rw [e]; linarith [g t b hb]

theorem order_half (L : List Law) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    {M : List Law} (h : L.Perm M) :
    opt L 1 / 2 ≤ online 1 (opt L 1/2) b M := by
  rw [opt_perm h]
  exact half _ _ hb rfl

theorem cap_couple (k : ℕ) (t b : ℝ) (L : List Law) (f : ℕ → ℝ) :
    walk k t b L f = walk (k+1) t b L (fun j => f (min j k)) := by
  induction L generalizing f with
  | nil => simp [walk]
  | cons d L ih =>
    rw [walk,walk,ih,ih]
    have he (j : ℕ) : step k (min j k) = min (step (k+1) j) k := by
      unfold step; split_ifs <;> omega
    simp only [he]

theorem capacity (k : ℕ) (t : ℝ) {b : ℝ} (L : List Law) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    a k t b L ≤ a (k+1) t b L ∧
    m (k+1) t b L - m k t b L = 1-a (k+1) t b L := by
  constructor
  · unfold a; rw [cap_couple]
    apply walk_mono _ _ _ hb
    intro j _
    unfold room; split_ifs <;> first | norm_num1; done | omega
  · have e := walk_mono (k+1) t L hb
      (f:=fun j : ℕ => (min j k:ℕ) |> Nat.cast)
      (g:=fun j : ℕ => (-1:ℝ)+1*(j:ℝ)+1*room (k+1) j)
    have he (j : ℕ) (hj : j ≤ k+1) :
        (↑(min j k):ℝ) = (-1:ℝ)+1*(j:ℝ)+1*room (k+1) j := by
      unfold room; split
      · rw [min_eq_left (by omega : j ≤ k)]; ring
      · rw [show j = k+1 by omega,min_eq_right (by omega : k ≤ k+1)]; push_cast; ring
    have eq := le_antisymm (e fun j hj => (he j hj).le)
      (walk_mono (k+1) t L hb fun j hj => (he j hj).ge)
    rw [walk_lin] at eq
    unfold m a; rw [cap_couple k]
    linarith

theorem scarcity (k : ℕ) (t : ℝ) {b : ℝ} (L : List Law) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    t*(1-a (k+1) t b L) ≤ online (k+1) t b L - online k t b L ∧
    online (k+1) t b L - online k t b L ≤
      t*(1-a (k+1) t b L) + (1-a k t b L)*extra t L := by
  have hr : rent k t b L ≤ rent (k+1) t b L ∧ rent (k+1) t b L ≤ extra t L := by
    induction L with
    | nil => simp [rent,tally,extra]
    | cons d L ih =>
      have he : extra t (d::L) = excess t d + extra t L := by simp [extra]
      unfold rent at *
      rw [he,tally,tally]
      constructor
      · linarith [mul_le_mul_of_nonneg_right (capacity k t L hb).1 (ex_pos t d)]
      · linarith [mul_le_mul_of_nonneg_right (a_range (k+1) t L hb).2 (ex_pos t d)]
  rw [decomposition,decomposition,← (capacity k t L hb).2]
  constructor <;> linarith [rent_bound k t L hb]


theorem test_bound {n k u z : ℝ} (hn : 0 < n) (hk : 0 < k) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hz : 0 ≤ z) (hc : n*k*(1-u)^3 ≤ u^2*(n-k*(1-u)))
    (ht : (1-z)^2*(n-k*z) ≤ n*k*z^3) : 1-z ≤ u := by
  by_contra! h
  have he : z < 1-u := by linarith
  have hz' : 0 < 1-u := hz.trans_lt he
  have l : n*k*z^3 < n*k*(1-u)^3 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ he hz (by decide)) (by positivity)
  have e : 0 < u^2*(n-k*(1-u)) :=
    lt_of_lt_of_le (by positivity : 0 < n*k*(1-u)^3) hc
  have g : 0 ≤ n-k*(1-u) := by
    by_contra! a; exact (not_le.mpr e) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) a.le)
  have f := mul_le_mul (show u^2 ≤ (1-z)^2 by nlinarith [hu.1])
    (show n-k*(1-u) ≤ n-k*z by nlinarith) g (sq_nonneg _)
  linarith

theorem robust (k : ℕ) (t : ℝ) {b : ℝ} (L M : List Law) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (h : L.Perm M) (hz : t = 0 ∨ gap k L t b = 0) (ht : 0 ≤ t) :
    online k t b M - online k t b L ≤ (1-a k t b L)*opt L k := by
  have e := identity t b k M
  rw [← opt_perm h] at e
  linarith [priced k t L hb ht hz,(clean t hb k M []).1]

theorem adjacent (k : ℕ) (t b : ℝ) (L M : List Law) (d e : Law) :
    online k t b (M ++ d::e::L) - online k t b (M ++ e::d::L) =
    (a k t b L - walk k t b L (fun j => room k (step k j))) *
      (q t b d * earn t b e - q t b e * earn t b d) := by
  induction M with
  | nil => exact exchange k t L d e
  | cons c M ih =>
    have he : a k t b (M ++ d::e::L) = a k t b (M ++ e::d::L) :=
      walk_perm k t _ ((List.Perm.swap e d L).append_left M) _
    unfold online at *
    rw [List.cons_append,List.cons_append,tally,tally,he]; linarith

theorem stopping (p c u v : ℝ) (hp : 0 < p) (hh : c ≤ 1)
    (hu : u ≤ 1) : c + (1-c)*(p*(u*(1/p)) + (1-p)*(v*0)) ≤ 1 := by
  have e : p*(u*(1/p)) = u := by field_simp
  rw [e]; nlinarith

theorem slack_stock (k : ℕ) (t b : ℝ) (L : List Law) (hk : L.length < k) :
    a k t b L = 1 := by
  suffices ∀ f : ℕ → ℝ, (∀ j ≤ L.length, f j = 1) → walk k t b L f = 1 from
    this _ fun j hj => if_pos (hj.trans_lt hk)
  clear hk
  induction L with
  | nil => exact fun f h => h 0 le_rfl
  | cons d L ih =>
    intro f h
    rw [walk,ih f (fun j hj => h j (by simp; omega)),
      ih (fun j => f (step k j)) (fun j hj => h _ (by
        rw [List.length_cons]; unfold step; split <;> omega))]
    ring

theorem abundant (k : ℕ) (L : List Law) (hk : L.length ≤ k)
    {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) : online k 0 b L = opt L k := by
  have h : online k 0 b L = extra 0 L := by
    induction L with
    | nil => simp [online,tally,extra]
    | cons d L ih =>
      rw [List.length_cons] at hk
      unfold online at *
      rw [tally,ih (by omega),slack_stock k 0 b L (by omega),splitEarn]
      simp [extra,add_comm]
  exact le_antisymm (by linarith [identity 0 b k L,(clean 0 hb k L []).1])
    (by linarith [dual (le_refl (0:ℝ)) L k])
end
end Posted
