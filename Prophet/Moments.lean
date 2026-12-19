import Prophet.Sales
namespace Posted
noncomputable section

theorem mean_range (k : ℕ) (t : ℝ) {b : ℝ} (L : List Law) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    k * (1-a k t b L) ≤ m k t b L ∧ m k t b L ≤ k := by
  have h := walk_mono k t L hb (f:=fun j => (k:ℝ) + 0*(j:ℝ) + (-(k:ℝ))*room k j)
      (g:=Nat.cast) (by
        intro j hj; unfold room; split
        · simp
        · rename_i hn; have : j = k := by omega
          simp [this])
  rw [walk_lin] at h
  constructor
  · unfold a m; linarith
  · rw [← walk_const k t b L (k:ℝ)]
    exact walk_mono k t L hb fun _ hj => by exact_mod_cast hj

theorem square_add (k : ℕ) (t b : ℝ) (L : List Law) (d : Law) :
    s k t b (d::L) = s k t b L + q t b d*a k t b L +
    2*q t b d*(m k t b L - k*(1-a k t b L)) := by
  have aux (f g : ℕ → ℝ) (h : ∀ j ≤ k, f j = g j) :
      walk k t b L f = walk k t b L g := by
    induction L generalizing f g with
    | nil => exact h 0 (Nat.zero_le _)
    | cons e L ih =>
      rw [walk,walk,ih f g h]
      congr 2
      apply ih; intro j hj; apply h; unfold step; split <;> omega
  have he := aux (fun j => (step k j:ℝ)^2)
    (fun j : ℕ => (0:ℝ) + 1*(j:ℝ)^2 + 1*(-2*(k:ℝ) + 2*(j:ℝ) + (2*(k:ℝ)+1)*room k j)) (by
      intro j hj; unfold step room; split
      · push_cast; ring
      · rename_i hn; have : j = k := by omega
        rw [this]; ring)
  unfold s a m
  rw [walk,he,walk_lin,walk_lin]; ring

theorem var_step (n x y z d : ℝ) (hn : 0 < n)
    (h : n*(y-x^2) ≤ n*x-x^2) (hu : z ≤ y + d + 2*x*d) :
    (n+1)*(z-(x+d)^2) ≤ (n+1)*(x+d)-(x+d)^2 := by
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ n+1 by linarith),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ n*(n+1) by positivity),sq_nonneg (n*d-x)]

theorem variance (k : ℕ) (t : ℝ) {b : ℝ} (L : List Law) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    L.length*(s k t b L - (m k t b L)^2) ≤ L.length*m k t b L - (m k t b L)^2 := by
  induction L with
  | nil => simp [m,walk]
  | cons d L ih =>
    rw [List.length_cons,Nat.cast_succ,m_add]
    have h := (mean_range k t L hb).2
    have hu : s k t b (d::L) ≤ s k t b L + q t b d*a k t b L +
        2*m k t b L*(q t b d*a k t b L) := by
      rw [square_add]
      linarith only [mul_nonneg (q_range hb t d).1
        (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (a_range k t L hb).2))]
    cases L with
    | nil => simp [s,m,walk] at hu ⊢; linarith
    | cons e L => exact var_step _ _ _ _ _ (by simp; positivity) ih hu

theorem lower_alg (k x y u : ℝ) (hu : 0 < u)
    (h : 0 ≤ (u^2*k^2 - 2*u*(k-x)*k) + (-2*u^2*k+2*u*(k-x))*x + u^2*y +
      (k-x)^2*u) : (1-u)*(k-x)^2 ≤ u*(y-x^2) := by
  apply le_of_mul_le_mul_left _ hu
  linarith only [h]

theorem lower (k : ℕ) (t : ℝ) {b : ℝ} (L : List Law) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 < a k t b L) :
    (1-a k t b L)*(k-m k t b L)^2 ≤ a k t b L*(s k t b L-(m k t b L)^2) := by
  let u := a k t b L
  let x := m k t b L
  let K : ℝ := k
  let F := fun j : ℕ => (u^2*K^2 - 2*u*(K-x)*K) +
    (-2*u^2*K+2*u*(K-x))*(j:ℝ) + u^2*(j:ℝ)^2
  have h := walk_mono k t L hb (f:=fun _ => 0)
    (g:=fun j => (0:ℝ) + 1*F j + (K-x)^2*room k j) (by
      intro j hj; unfold F room; split
      · linarith only [sq_nonneg (u*((j:ℝ)-K)+(K-x))]
      · rename_i hn; have : j = k := by omega
        rw [this]; unfold K; apply le_of_eq; ring)
  unfold F at h
  rw [walk_const,walk_lin,walk_lin,one_mul,zero_add] at h
  exact lower_alg _ _ _ _ ha h
end
end Posted
