# Granular assumption record

Each row gives the full Lean type, including implicit parameters, premises and conclusion. The source links define the bundled economic predicates. The paper explains their meaning.

| Declaration and source | Lean signature |
|---|---|
| [Posted.realize](Prophet/Auction.lean) | `(D : List Posted.Buyer) (A : Posted.Alloc) (h : Posted.Stable D A) : ∃ P, Posted.Truth true D A P` |
| [Posted.change_vars](Prophet/Auction.lean) | `(D : List Posted.Buyer) (f : List ℝ → ℝ) : Posted.joint (Posted.scores D) f = Posted.joint (Posted.raw D) fun xs => f (Posted.types D xs)` |
| [Posted.joint_sum](Prophet/Auction.lean) | `(L : List Posted.Law) (f g : List ℝ → ℝ) : (Posted.joint L fun xs => f xs + g xs) = Posted.joint L f + Posted.joint L g` |
| [Posted.swap_avg](Prophet/Auction.lean) | `(d : Posted.Law) (L : List Posted.Law) (f : ℝ → List ℝ → ℝ) : (Posted.avg d fun x => Posted.joint L (f x)) = Posted.joint L fun xs => Posted.avg d fun x => f x xs` |
| [Posted.payment_rule](Prophet/Auction.lean) | `(D : List Posted.Buyer) (A : Posted.Alloc) (P : Posted.Pay) (b : Bool) (h : Posted.Truth b D A P) : Posted.revenue D P ≤ Posted.value D A ∧ (b = true → Posted.revenue D P = Posted.value D A)` |
| [Posted.winner](Prophet/Auction.lean) | `(xs : List ℝ) (k : ℕ) : List.count true (Posted.chooseBest xs k) ≤ k ∧ Posted.dot xs (Posted.chooseBest xs k) = Posted.best xs k` |
| [Posted.capBound](Prophet/Auction.lean) | `(xs : List ℝ) (z : List Bool) (k : ℕ) (h : List.count true z ≤ k) : Posted.dot xs z ≤ Posted.best xs k` |
| [Posted.switch](Prophet/Auction.lean) | `(u v : List ℝ) (x y : ℝ) (z : List Bool) : Posted.dot (u ++ x :: v) z - Posted.dot (u ++ y :: v) z = if (List.drop u.length z).headD false = true then x - y else 0` |
| [Posted.monotone_win](Prophet/Auction.lean) | `(u v : List ℝ) (x y : ℝ) (k : ℕ) (h : x ≤ y) (hx : (List.drop u.length (Posted.chooseBest (u ++ x :: v) k)).headD false = true) : (List.drop u.length (Posted.chooseBest (u ++ y :: v) k)).headD false = true` |
| [Posted.stable_win](Prophet/Auction.lean) | `(D : List Posted.Buyer) (k : ℕ) (u : List ℝ) : Posted.Stable D fun xs => List.drop u.length (Posted.chooseBest (u ++ Posted.types D xs) k)` |
| [Posted.auction](Prophet/Auction.lean) | `(D : List Posted.Buyer) (k : ℕ) : (∀ (A : Posted.Alloc) (P : Posted.Pay), Posted.feasible k A → Posted.Truth false D A P → Posted.revenue D P ≤ Posted.myerson D k) ∧ ∃ A P, Posted.feasible k A ∧ Posted.Truth false D A P ∧ Posted.revenue D P = Posted.myerson D k` |
| [Posted.revenue_half](Prophet/Auction.lean) | `(D : List Posted.Buyer) : Posted.myerson D 1 / 2 ≤ Posted.online 1 (Posted.myerson D 1 / 2) 1 (Posted.scores D)` |
| [Posted.revenue_multi](Prophet/Auction.lean) | `(D : List Posted.Buyer) (k : ℕ) (hk : 2 ≤ k) : ∃ t b, 0 ≤ t ∧ b ∈ Set.Icc 0 1 ∧ ∀ (E : List Posted.Buyer), D.Perm E → Posted.rate ↑D.length ↑k * Posted.myerson E k ≤ Posted.online k t b (Posted.scores E)` |
| [Posted.gap_cont](Prophet/Balance.lean) | `(k : ℕ) (L : List Posted.Law) (t : ℝ) : Continuous (Posted.gap k L t)` |
| [Posted.gate_same](Prophet/Balance.lean) | `(k : ℕ) (L : List Posted.Law) (t b v c : ℝ) (h : ∀ x ∈ Posted.atoms L, Posted.gate t b x = Posted.gate v c x) : Posted.gap k L t b = Posted.gap k L v c` |
| [Posted.empty_gap](Prophet/Balance.lean) | `(k : ℕ) (L : List Posted.Law) (t : ℝ) (h : ∀ x ∈ Posted.atoms L, x ≤ t) : Posted.gap k L t 0 ≤ 0` |
| [Posted.select_price](Prophet/Balance.lean) | `(k : ℕ) (L : List Posted.Law) : ∃ t b, 0 ≤ t ∧ b ∈ Set.Icc 0 1 ∧ Posted.gap k L t b ≤ 0 ∧ (t = 0 ∨ Posted.gap k L t b = 0)` |
| [Posted.rate_gt](Prophet/Balance.lean) | `{n k : ℝ} (hn : 0 ≤ n) (hk : 2 ≤ k) : 1 / 2 < Posted.rate n k` |
| [Posted.cubic_alg](Prophet/Balance.lean) | `{n k x u y : ℝ} (hn : 0 ≤ n) (hk : 0 < k) (hu : u ≤ 1) (hl : k * (1 - u) ≤ x) (hg : x ≤ k * u) (h₁ : (1 - u) * (k - x) ^ 2 ≤ u * (y - x ^ 2)) (h₂ : n * (y - x ^ 2) ≤ n * x - x ^ 2) : n * k * (1 - u) ^ 3 ≤ u ^ 2 * (n - k * (1 - u))` |
| [Posted.cubic](Prophet/Balance.lean) | `(k : ℕ) (hk : 0 < k) (t : ℝ) {b : ℝ} (L : List Posted.Law) (hb : b ∈ Set.Icc 0 1) (hg : Posted.gap k L t b ≤ 0) : 1 / 2 ≤ Posted.a k t b L ∧ ↑L.length * ↑k * (1 - Posted.a k t b L) ^ 3 ≤ Posted.a k t b L ^ 2 * (↑L.length - ↑k * (1 - Posted.a k t b L))` |
| [Posted.rate_bound](Prophet/Balance.lean) | `{n k u : ℝ} (hn : 0 ≤ n) (hk : 0 < k) (hl : 1 / 2 ≤ u) (hu : u ≤ 1) (hc : n * k * (1 - u) ^ 3 ≤ u ^ 2 * (n - k * (1 - u))) : Posted.rate n k ≤ u` |
| [Posted.priced](Prophet/Balance.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) (hb : b ∈ Set.Icc 0 1) (ht : 0 ≤ t) (hz : t = 0 ∨ Posted.gap k L t b = 0) : Posted.a k t b L * Posted.opt L k ≤ Posted.online k t b L` |
| [Posted.multi](Prophet/Balance.lean) | `(k : ℕ) (hk : 2 ≤ k) (L : List Posted.Law) : ∃ t b, 0 ≤ t ∧ b ∈ Set.Icc 0 1 ∧ ∀ (M : List Posted.Law), L.Perm M → Posted.rate ↑L.length ↑k * Posted.opt M k ≤ Posted.online k t b M` |
| [Posted.avg_const](Prophet/Base.lean) | `(d : Posted.Law) (c : ℝ) : (Posted.avg d fun x => c) = c` |
| [Posted.avg_mono](Prophet/Base.lean) | `(d : Posted.Law) {f g : ℝ → ℝ} (h : ∀ x ∈ d.supp, f x ≤ g x) : Posted.avg d f ≤ Posted.avg d g` |
| [Posted.avg_add](Prophet/Base.lean) | `(d : Posted.Law) (f g : ℝ → ℝ) : (Posted.avg d fun x => f x + g x) = Posted.avg d f + Posted.avg d g` |
| [Posted.splitEarn](Prophet/Base.lean) | `(t b : ℝ) (d : Posted.Law) : Posted.earn t b d = t * Posted.q t b d + Posted.excess t d` |
| [Posted.q_range](Prophet/Base.lean) | `{b : ℝ} (hb : b ∈ Set.Icc 0 1) (t : ℝ) (d : Posted.Law) : Posted.q t b d ∈ Set.Icc 0 1` |
| [Posted.ex_pos](Prophet/Base.lean) | `(t : ℝ) (d : Posted.Law) : 0 ≤ Posted.excess t d` |
| [Posted.joint_mono](Prophet/Base.lean) | `(L : List Posted.Law) {f g : List ℝ → ℝ} (h : ∀ (xs : List ℝ), f xs ≤ g xs) : Posted.joint L f ≤ Posted.joint L g` |
| [Posted.joint_add](Prophet/Base.lean) | `(L : List Posted.Law) (c : ℝ) (f : List ℝ → ℝ) : (Posted.joint L fun xs => c + f xs) = c + Posted.joint L f` |
| [Posted.joint_const](Prophet/Base.lean) | `(L : List Posted.Law) (c : ℝ) : (Posted.joint L fun x => c) = c` |
| [Posted.opt_pos](Prophet/Base.lean) | `(L : List Posted.Law) (k : ℕ) : 0 ≤ Posted.opt L k` |
| [Posted.dual_path](Prophet/Base.lean) | `{t : ℝ} (ht : 0 ≤ t) (xs : List ℝ) (k : ℕ) : Posted.best xs k ≤ ↑k * t + Posted.overflow t xs` |
| [Posted.dual](Prophet/Base.lean) | `{t : ℝ} (ht : 0 ≤ t) (L : List Posted.Law) (k : ℕ) : Posted.opt L k ≤ ↑k * t + Posted.extra t L` |
| [Posted.interim](Prophet/Interim.lean) | `(d : Posted.Buyer) (u p : ℝ → ℝ) (h : Posted.Bic d u p) : Posted.avg d.toLaw p ≤ Posted.avg d.toLaw fun x => d.phi x * u x` |
| [Posted.bayes_bound](Prophet/Interim.lean) | `(R : List Posted.Row) (k : ℕ) (h : Posted.Marginals R k) : (List.map (fun i => Posted.avg i.d.toLaw i.p) R).sum ≤ Posted.myerson (List.map Posted.Row.d R) k` |
| [Posted.Buyer.ne](Prophet/Iron.lean) | `(d : Posted.Buyer) : d.supp.Nonempty` |
| [Posted.Buyer.below](Prophet/Iron.lean) | `(d : Posted.Buyer) {x : ℝ} (hx : x ∈ d.supp) : x < d.stop` |
| [Posted.Buyer.decreasing](Prophet/Iron.lean) | `(d : Posted.Buyer) {p r : ℝ} (hp : p ∈ d.menu) (h : p < r) (hr : r ∈ d.menu) : d.demand r < d.demand p` |
| [Posted.Buyer.cross](Prophet/Iron.lean) | `(d : Posted.Buyer) {p r : ℝ} (hp : p ∈ d.menu) (hr : r ∈ d.menu) (h : p < r) (t : ℝ) : d.margin t p - d.margin t r = (d.slope p r - t) * (d.demand p - d.demand r)` |
| [Posted.Buyer.cut_exists](Prophet/Iron.lean) | `(d : Posted.Buyer) {x : ℝ} (hx : x ∈ d.supp) : ∃ v, d.Cuts x v` |
| [Posted.Buyer.cuts](Prophet/Iron.lean) | `(d : Posted.Buyer) {x : ℝ} (hx : x ∈ d.supp) : d.Cuts x (d.phi x)` |
| [Posted.Buyer.monotone](Prophet/Iron.lean) | `(d : Posted.Buyer) {x y : ℝ} (hx : x ∈ d.supp) (hy : y ∈ d.supp) (h : x ≤ y) : d.phi x ≤ d.phi y` |
| [Posted.Buyer.thresholds](Prophet/Iron.lean) | `(d : Posted.Buyer) (t : ℝ) (weak : Bool) : ∃ p, d.Optimal t p ∧ ∀ x ∈ d.supp, p ≤ x ↔ if weak = true then t ≤ d.phi x else t < d.phi x` |
| [Posted.Buyer.same_price](Prophet/Iron.lean) | `(d : Posted.Buyer) {p r : ℝ} (hp : p ∈ d.menu) (hr : r ∈ d.menu) (h : ∀ x ∈ d.supp, p ≤ x ↔ r ≤ x) : p = r` |
| [Posted.Buyer.call](Prophet/Iron.lean) | `(d : Posted.Buyer) (t p : ℝ) (ho : d.Optimal t p) : d.margin t p = Posted.avg d.toLaw fun x => max (d.phi x - t) 0` |
| [Posted.Buyer.frontier](Prophet/Iron.lean) | `(d : Posted.Buyer) (t : ℝ) (weak : Bool) : ∃ p ∈ d.menu, (∀ x ∈ d.supp, p ≤ x ↔ if weak = true then t ≤ d.phi x else t < d.phi x) ∧ d.Money p = d.virtual p` |
| [Posted.Buyer.ceiling](Prophet/Iron.lean) | `(d : Posted.Buyer) (p : ℝ) (hp : p ∈ d.supp) : d.Money p ≤ d.virtual p` |
| [Posted.mean_range](Prophet/Moments.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) (hb : b ∈ Set.Icc 0 1) : ↑k * (1 - Posted.a k t b L) ≤ Posted.m k t b L ∧ Posted.m k t b L ≤ ↑k` |
| [Posted.square_add](Prophet/Moments.lean) | `(k : ℕ) (t b : ℝ) (L : List Posted.Law) (d : Posted.Law) : Posted.s k t b (d :: L) = Posted.s k t b L + Posted.q t b d * Posted.a k t b L + 2 * Posted.q t b d * (Posted.m k t b L - ↑k * (1 - Posted.a k t b L))` |
| [Posted.var_step](Prophet/Moments.lean) | `(n x y z d : ℝ) (hn : 0 < n) (h : n * (y - x ^ 2) ≤ n * x - x ^ 2) (hu : z ≤ y + d + 2 * x * d) : (n + 1) * (z - (x + d) ^ 2) ≤ (n + 1) * (x + d) - (x + d) ^ 2` |
| [Posted.variance](Prophet/Moments.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) (hb : b ∈ Set.Icc 0 1) : ↑L.length * (Posted.s k t b L - Posted.m k t b L ^ 2) ≤ ↑L.length * Posted.m k t b L - Posted.m k t b L ^ 2` |
| [Posted.lower_alg](Prophet/Moments.lean) | `(k x y u : ℝ) (hu : 0 < u) (h : 0 ≤ u ^ 2 * k ^ 2 - 2 * u * (k - x) * k + (-2 * u ^ 2 * k + 2 * u * (k - x)) * x + u ^ 2 * y + (k - x) ^ 2 * u) : (1 - u) * (k - x) ^ 2 ≤ u * (y - x ^ 2)` |
| [Posted.lower](Prophet/Moments.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) (hb : b ∈ Set.Icc 0 1) (ha : 0 < Posted.a k t b L) : (1 - Posted.a k t b L) * (↑k - Posted.m k t b L) ^ 2 ≤ Posted.a k t b L * (Posted.s k t b L - Posted.m k t b L ^ 2)` |
| [Posted.quote_exists](Prophet/Offers.lean) | `(D : List Posted.Buyer) (t b : ℝ) : ∃ C, List.map Posted.Quote.d C = D ∧ ∀ c ∈ C, Posted.valid t b c` |
| [Posted.cash_identity](Prophet/Offers.lean) | `(C : List Posted.Quote) (k : ℕ) (t b : ℝ) (h : ∀ c ∈ C, Posted.valid t b c) : Posted.receipts k b C = Posted.online k t b (Posted.scores (List.map Posted.Quote.d C)) ∧ ∀ (f : ℕ → ℝ), Posted.countSales k b C f = Posted.walk k t b (Posted.scores (List.map Posted.Quote.d C)) f` |
| [Posted.cash_multi](Prophet/Offers.lean) | `(D : List Posted.Buyer) (k : ℕ) (hk : 2 ≤ k) : ∃ t b C, 0 ≤ t ∧ b ∈ Set.Icc 0 1 ∧ List.map Posted.Quote.d C = D ∧ (∀ c ∈ C, Posted.valid t b c) ∧ ∀ (B : List Posted.Quote), C.Perm B → Posted.rate ↑D.length ↑k * Posted.myerson D k ≤ Posted.receipts k b B` |
| [Posted.cash_half](Prophet/Offers.lean) | `(D : List Posted.Buyer) : ∃ C, List.map Posted.Quote.d C = D ∧ (∀ c ∈ C, Posted.valid (Posted.myerson D 1 / 2) 1 c) ∧ ∀ (B : List Posted.Quote), C.Perm B → Posted.myerson D 1 / 2 ≤ Posted.receipts 1 1 B` |
| [Posted.Buyer.stop_zero](Prophet/Offers.lean) | `(d : Posted.Buyer) : d.demand d.stop = 0` |
| [Posted.Buyer.score_le](Prophet/Offers.lean) | `(d : Posted.Buyer) {x : ℝ} (hx : x ∈ d.supp) : d.phi x ≤ x` |
| [Posted.Buyer.top_score](Prophet/Offers.lean) | `(d : Posted.Buyer) {x : ℝ} (hx : x ∈ d.supp) (ht : ∀ y ∈ d.supp, y ≤ x) : d.phi x = x` |
| [Posted.revenue_witness](Prophet/Offers.lean) | `(p : ℝ) (hp : 0 < p) (hu : p < 1) : Posted.myerson [Posted.lottery p hp hu, Posted.certain] 1 = 2 - p ∧ Posted.online 1 1 1 (Posted.scores [Posted.lottery p hp hu, Posted.certain]) = 1 ∧ ∀ (t b : ℝ), b ∈ Set.Icc 0 1 → Posted.online 1 t b (Posted.scores [Posted.lottery p hp hu, Posted.certain]) ≤ 1` |
| [Posted.loss_pos](Prophet/Regret.lean) | `(t : ℝ) {b : ℝ} (hb : b ∈ Set.Icc 0 1) (d : Posted.Law) (M : List Posted.Law) (k : ℕ) : 0 ≤ Posted.loss t b d M k` |
| [Posted.telescope](Prophet/Regret.lean) | `(t b : ℝ) (k : ℕ) (L : List Posted.Law) (d : Posted.Law) (M : List Posted.Law) : Posted.future t b k L (d :: M) = Posted.charge t b k L d M + Posted.a k t b L * Posted.earn t b d + Posted.future t b k (d :: L) M` |
| [Posted.gap_identity](Prophet/Regret.lean) | `(t b : ℝ) (k : ℕ) (L M : List Posted.Law) : Posted.opt (L.reverse ++ M) k = Posted.online k t b L + Posted.future t b k L M + Posted.regret t b k L M` |
| [Posted.clean](Prophet/Regret.lean) | `(t : ℝ) {b : ℝ} (hb : b ∈ Set.Icc 0 1) (k : ℕ) (L M : List Posted.Law) : 0 ≤ Posted.regret t b k L M ∧ (Posted.regret t b k L M = 0 ↔ ∀ (U : List Posted.Law) (d : Posted.Law) (V : List Posted.Law), L = V ++ d :: U → Posted.charge t b k U d (V.reverse ++ M) = 0)` |
| [Posted.best_perm](Prophet/Regret.lean) | `{xs ys : List ℝ} (h : xs.Perm ys) (k : ℕ) : Posted.best xs k = Posted.best ys k` |
| [Posted.opt_perm](Prophet/Regret.lean) | `{L M : List Posted.Law} (h : L.Perm M) (k : ℕ) : Posted.opt L k = Posted.opt M k` |
| [Posted.identity](Prophet/Regret.lean) | `(t b : ℝ) (k : ℕ) (L : List Posted.Law) : Posted.opt L k = Posted.online k t b L + Posted.regret t b k L []` |
| [Posted.equivalence](Prophet/Regret.lean) | `(t : ℝ) {b : ℝ} (hb : b ∈ Set.Icc 0 1) (k : ℕ) (D : List Posted.Buyer) : (Posted.online k t b (Posted.scores D) = Posted.myerson D k ↔ ∀ (U : List Posted.Law) (d : Posted.Law) (V : List Posted.Law), Posted.scores D = V ++ d :: U → Posted.charge t b k U d V.reverse = 0) ∧ ∀ (r : ℝ), r * Posted.myerson D k ≤ Posted.online k t b (Posted.scores D) ↔ Posted.regret t b k (Posted.scores D) [] ≤ (1 - r) * Posted.myerson D k` |
| [Posted.push](Prophet/Revenue.lean) | `(d : Posted.Buyer) (f : ℝ → ℝ) : Posted.avg d.law f = Posted.avg d.toLaw fun x => f (d.phi x)` |
| [Posted.implement](Prophet/Revenue.lean) | `(d : Posted.Buyer) (t b : ℝ) : ∃ p r, Posted.Offer d t b p r` |
| [Posted.revenue_le](Prophet/Revenue.lean) | `(d : Posted.Buyer) (w : ℝ → Bool) (p : ℝ → ℝ) (h : Posted.IC d w p) : Posted.avg d.toLaw p ≤ Posted.net d w` |
| [Posted.critical](Prophet/Revenue.lean) | `(d : Posted.Buyer) (w : ℝ → Bool) (h : ∀ x ∈ d.supp, ∀ y ∈ d.supp, d.phi x ≤ d.phi y → w x = true → w y = true) : ∃ p, Posted.IC d w p ∧ Posted.avg d.toLaw p = Posted.net d w` |
| [Posted.walk_lin](Prophet/Sales.lean) | `(k : ℕ) (t b : ℝ) (L : List Posted.Law) (f g : ℕ → ℝ) (c u v : ℝ) : (Posted.walk k t b L fun j => c + u * f j + v * g j) = c + u * Posted.walk k t b L f + v * Posted.walk k t b L g` |
| [Posted.walk_const](Prophet/Sales.lean) | `(k : ℕ) (t b : ℝ) (L : List Posted.Law) (c : ℝ) : (Posted.walk k t b L fun x => c) = c` |
| [Posted.walk_mono](Prophet/Sales.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) (hb : b ∈ Set.Icc 0 1) {f g : ℕ → ℝ} (h : ∀ j ≤ k, f j ≤ g j) : Posted.walk k t b L f ≤ Posted.walk k t b L g` |
| [Posted.a_range](Prophet/Sales.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) (hb : b ∈ Set.Icc 0 1) : Posted.a k t b L ∈ Set.Icc 0 1` |
| [Posted.a_drop](Prophet/Sales.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) (hb : b ∈ Set.Icc 0 1) (d : Posted.Law) : Posted.a k t b (d :: L) ≤ Posted.a k t b L` |
| [Posted.m_add](Prophet/Sales.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) (d : Posted.Law) : Posted.m k t b (d :: L) = Posted.m k t b L + Posted.q t b d * Posted.a k t b L` |
| [Posted.decomposition](Prophet/Sales.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) : Posted.online k t b L = t * Posted.m k t b L + Posted.rent k t b L` |
| [Posted.rent_bound](Prophet/Sales.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) (hb : b ∈ Set.Icc 0 1) : Posted.a k t b L * Posted.extra t L ≤ Posted.rent k t b L` |
| [Posted.guarantee](Prophet/Sales.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) (hb : b ∈ Set.Icc 0 1) (ht : 0 ≤ t) {r : ℝ} (hr : 0 ≤ r) (hu : r * ↑k ≤ Posted.m k t b L) (ha : r ≤ Posted.a k t b L) : r * Posted.opt L k ≤ Posted.online k t b L` |
| [Posted.one_sum](Prophet/Sales.lean) | `(t : ℝ) {b : ℝ} (L : List Posted.Law) : Posted.m 1 t b L + Posted.a 1 t b L = 1` |
| [Posted.half](Prophet/Sales.lean) | `(t : ℝ) {b : ℝ} (L : List Posted.Law) (hb : b ∈ Set.Icc 0 1) (he : t = Posted.opt L 1 / 2) : Posted.opt L 1 / 2 ≤ Posted.online 1 t b L` |
| [Posted.walk_perm](Prophet/Sales.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) {M : List Posted.Law} (h : L.Perm M) (f : ℕ → ℝ) : Posted.walk k t b L f = Posted.walk k t b M f` |
| [Posted.exchange](Prophet/Sales.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) (d e : Posted.Law) : Posted.online k t b (d :: e :: L) - Posted.online k t b (e :: d :: L) = (Posted.a k t b L - Posted.walk k t b L fun j => Posted.room k (Posted.step k j)) * (Posted.q t b d * Posted.earn t b e - Posted.q t b e * Posted.earn t b d)` |
| [Posted.witness](Prophet/Sharp.lean) | `(p : ℝ) (hp : 0 < p) (hu : p < 1) : Posted.opt [Posted.rare p hp hu, Posted.sure] 1 = 2 - p ∧ Posted.online 1 1 1 [Posted.rare p hp hu, Posted.sure] = 1 ∧ ∀ (t b : ℝ), b ∈ Set.Icc 0 1 → Posted.online 1 t b [Posted.rare p hp hu, Posted.sure] ≤ 1` |
| [Posted.sharp](Prophet/Sharp.lean) | `{r : ℝ} (hr : 1 / 2 < r) : ∃ L, L.length = 2 ∧ ∀ (t b : ℝ), b ∈ Set.Icc 0 1 → Posted.online 1 t b L < r * Posted.opt L 1` |
| [Posted.order_half](Prophet/Sharp.lean) | `(L : List Posted.Law) {b : ℝ} (hb : b ∈ Set.Icc 0 1) {M : List Posted.Law} (h : L.Perm M) : Posted.opt L 1 / 2 ≤ Posted.online 1 (Posted.opt L 1 / 2) b M` |
| [Posted.cap_couple](Prophet/Sharp.lean) | `(k : ℕ) (t b : ℝ) (L : List Posted.Law) (f : ℕ → ℝ) : Posted.walk k t b L f = Posted.walk (k + 1) t b L fun j => f (min j k)` |
| [Posted.capacity](Prophet/Sharp.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) (hb : b ∈ Set.Icc 0 1) : Posted.a k t b L ≤ Posted.a (k + 1) t b L ∧ Posted.m (k + 1) t b L - Posted.m k t b L = 1 - Posted.a (k + 1) t b L` |
| [Posted.scarcity](Prophet/Sharp.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L : List Posted.Law) (hb : b ∈ Set.Icc 0 1) : t * (1 - Posted.a (k + 1) t b L) ≤ Posted.online (k + 1) t b L - Posted.online k t b L ∧ Posted.online (k + 1) t b L - Posted.online k t b L ≤ t * (1 - Posted.a (k + 1) t b L) + (1 - Posted.a k t b L) * Posted.extra t L` |
| [Posted.test_bound](Prophet/Sharp.lean) | `{n k u z : ℝ} (hn : 0 < n) (hk : 0 < k) (hu : u ∈ Set.Icc 0 1) (hz : 0 ≤ z) (hc : n * k * (1 - u) ^ 3 ≤ u ^ 2 * (n - k * (1 - u))) (ht : (1 - z) ^ 2 * (n - k * z) ≤ n * k * z ^ 3) : 1 - z ≤ u` |
| [Posted.robust](Prophet/Sharp.lean) | `(k : ℕ) (t : ℝ) {b : ℝ} (L M : List Posted.Law) (hb : b ∈ Set.Icc 0 1) (h : L.Perm M) (hz : t = 0 ∨ Posted.gap k L t b = 0) (ht : 0 ≤ t) : Posted.online k t b M - Posted.online k t b L ≤ (1 - Posted.a k t b L) * Posted.opt L k` |
| [Posted.adjacent](Prophet/Sharp.lean) | `(k : ℕ) (t b : ℝ) (L M : List Posted.Law) (d e : Posted.Law) : Posted.online k t b (M ++ d :: e :: L) - Posted.online k t b (M ++ e :: d :: L) = (Posted.a k t b L - Posted.walk k t b L fun j => Posted.room k (Posted.step k j)) * (Posted.q t b d * Posted.earn t b e - Posted.q t b e * Posted.earn t b d)` |
| [Posted.stopping](Prophet/Sharp.lean) | `(p c u v : ℝ) (hp : 0 < p) (hh : c ≤ 1) (hu : u ≤ 1) : c + (1 - c) * (p * (u * (1 / p)) + (1 - p) * (v * 0)) ≤ 1` |
| [Posted.slack_stock](Prophet/Sharp.lean) | `(k : ℕ) (t b : ℝ) (L : List Posted.Law) (hk : L.length < k) : Posted.a k t b L = 1` |
| [Posted.abundant](Prophet/Sharp.lean) | `(k : ℕ) (L : List Posted.Law) (hk : L.length ≤ k) {b : ℝ} (hb : b ∈ Set.Icc 0 1) : Posted.online k 0 b L = Posted.opt L k` |
