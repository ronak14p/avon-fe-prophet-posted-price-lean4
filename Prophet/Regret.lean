import Prophet.Auction
namespace Posted
noncomputable section

def loss (t b : ℝ) (d : Law) (M : List Law) : ℕ → ℝ
  | 0 => 0
  | j+1 => opt (d::M) (j+1) - ((1-q t b d)*opt M (j+1) + q t b d*opt M j + earn t b d)

theorem loss_pos (t : ℝ) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (d : Law) (M : List Law)
    (k : ℕ) : 0 ≤ loss t b d M k := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [loss,sub_nonneg]
    have e : (1-q t b d)*opt M (k+1) + q t b d*opt M k + earn t b d =
        avg d (fun x => (1-gate t b x)*opt M (k+1) + gate t b x*(x+opt M k)) := by
      have c := avg_const d (opt M (k+1))
      unfold q earn
      rw [sub_mul,one_mul]
      have h : ∑ x ∈ d.supp, d.w x * opt M (k+1) = opt M (k+1) := c
      unfold avg
      rw [Finset.sum_mul,Finset.sum_mul]
      calc
        _ = (∑ x ∈ d.supp, d.w x * opt M (k+1)) -
            (∑ x ∈ d.supp, d.w x * gate t b x * opt M (k+1)) +
            (∑ x ∈ d.supp, d.w x * gate t b x * opt M k) +
            (∑ x ∈ d.supp, d.w x * (gate t b x*x)) := by rw [h]
        _ = _ := by
          rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intros; ring
    rw [e]
    apply avg_mono
    intro x _
    have g : gate t b x ∈ Set.Icc (0:ℝ) 1 := by
      obtain ⟨l,r⟩ := hb
      unfold gate; split_ifs <;> constructor <;> linarith
    let F := fun xs => best (x::xs) (k+1)
    have c : opt M (k+1) ≤ joint M F := joint_mono M fun _ => le_max_left _ _
    have f : x + opt M k ≤ joint M F := by
      unfold opt; rw [← joint_add]
      exact joint_mono M fun _ => le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_left c (sub_nonneg.mpr g.2),
      mul_le_mul_of_nonneg_left f g.1]

def future (t b : ℝ) (k : ℕ) (L M : List Law) :=
  walk k t b L fun j => opt M (k-j)

def charge (t b : ℝ) (k : ℕ) (L : List Law) (d : Law) (M : List Law) :=
  walk k t b L fun j => loss t b d M (k-j)

theorem telescope (t b : ℝ) (k : ℕ) (L : List Law) (d : Law) (M : List Law) :
    future t b k L (d::M) =
    charge t b k L d M + a k t b L * earn t b d + future t b k (d::L) M := by
  have z (N : List Law) : opt N 0 = 0 := by
    have e : (fun xs => best xs 0) = fun _ => (0:ℝ) := by funext xs; cases xs <;> rfl
    rw [opt,e,joint_const]
  have e : (fun j => loss t b d M (k-j)) = (fun j =>
      (0:ℝ) + 1*opt (d::M) (k-j) + (-1)*((0:ℝ) + earn t b d * room k j +
      1*((0:ℝ) + (1-q t b d)*opt M (k-j) + q t b d*opt M (k-step k j)))) := by
    funext j
    unfold step room
    split
    · rename_i h
      have l : k-j = (k-(j+1))+1 := by omega
      rw [l,loss]; ring
    · rename_i h
      rw [show k-j = 0 by omega,loss,z,z]; ring
  unfold future charge a
  rw [e,walk_lin,walk_lin,walk_lin,walk]; ring

def regret (t b : ℝ) (k : ℕ) : List Law → List Law → ℝ
  | [], _ => 0
  | d::L, M => regret t b k L (d::M) + charge t b k L d M

theorem gap_identity (t b : ℝ) (k : ℕ) (L M : List Law) :
    opt (L.reverse ++ M) k = online k t b L + future t b k L M + regret t b k L M := by
  induction L generalizing M with
  | nil => simp [online,tally,future,walk,regret]
  | cons d L ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih,telescope,regret]
    unfold online; rw [tally]; ring

theorem clean (t : ℝ) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (L M : List Law) :
    0 ≤ regret t b k L M ∧
    (regret t b k L M = 0 ↔ ∀ U d V, L = V ++ d::U → charge t b k U d (V.reverse ++ M) = 0) := by
  induction L generalizing M with
  | nil => simp [regret]
  | cons d L ih =>
    have h : 0 ≤ charge t b k L d M := by
      rw [← walk_const k t b L 0]
      exact walk_mono k t L hb fun _ _ => loss_pos t hb d M _
    obtain ⟨l,r⟩ := ih (d::M)
    rw [regret]
    refine ⟨add_nonneg l h,⟨fun he U e V hv => ?_,fun g => ?_⟩⟩
    · cases V with
      | nil =>
        simp at hv
        obtain ⟨rfl,rfl⟩ := hv
        simpa using (show charge t b k L d M = 0 by linarith)
      | cons f V =>
        simp only [List.cons_append,List.cons.injEq] at hv
        obtain ⟨rfl,g⟩ := hv
        simpa using r.mp (by linarith) U e V g
    · have c := g L d [] rfl
      simp only [List.reverse_nil,List.nil_append] at c
      rw [c,add_zero,r]
      intro U e V hv
      simpa using g U e (d::V) (by rw [hv]; rfl)

theorem best_perm {xs ys : List ℝ} (h : xs.Perm ys) (k : ℕ) : best xs k = best ys k := by
  induction h generalizing k with
  | nil => rfl
  | cons x h ih => cases k <;> simp only [best,ih]
  | trans _ _ ih jh => rw [ih,jh]
  | swap x y L =>
    have e : best L 0 = 0 := by cases L <;> rfl
    match k with
    | 0 => rfl
    | 1 => simp only [best,e,add_zero]; rw [max_assoc,max_assoc,max_comm x y]
    | k+2 =>
      simp only [best,← max_add_add_left]
      rw [max_max_max_comm,add_left_comm y x]

theorem opt_perm {L M : List Law} (h : L.Perm M) (k : ℕ) : opt L k = opt M k := by
  suffices ∀ f : List ℝ → ℝ, (∀ xs ys, xs.Perm ys → f xs = f ys) →
      joint L f = joint M f from this _ fun _ _ p => best_perm p k
  induction h with
  | nil => intros; rfl
  | trans _ _ ih jh => intro f hf; rw [ih f hf,jh f hf]
  | cons d h ih =>
    intro f hf; rw [joint,joint]
    apply congrArg (avg d)
    funext x
    exact ih _ fun _ _ p => hf _ _ (p.cons x)
  | swap x y L =>
    intro f hf
    simp only [joint,avg,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    have e : (fun xs => f (b::a::xs)) = fun xs => f (a::b::xs) := by
      funext xs; exact hf _ _ (.swap a b xs)
    rw [e]; ring

theorem identity (t b : ℝ) (k : ℕ) (L : List Law) :
    opt L k = online k t b L + regret t b k L [] := by
  have h := gap_identity t b k L []
  have e : future t b k L [] = 0 := by
    unfold future; simp only [opt,joint,best,walk_const]
  rw [List.append_nil,opt_perm (List.reverse_perm L),e,add_zero] at h
  exact h

theorem equivalence (t : ℝ) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (D : List Buyer) :
    (online k t b (scores D) = myerson D k ↔
      ∀ U d V, scores D = V ++ d::U → charge t b k U d V.reverse = 0) ∧
    (∀ r : ℝ, r*myerson D k ≤ online k t b (scores D) ↔
       regret t b k (scores D) [] ≤ (1-r)*myerson D k) := by
  have e : myerson D k = online k t b (scores D) + regret t b k (scores D) [] :=
    identity t b k _
  constructor
  · have h := (clean t hb k (scores D) []).2
    simp only [List.append_nil] at h
    rw [← h]; constructor <;> intro <;> linarith
  · intro r; constructor <;> intro <;> linarith
end
end Posted
