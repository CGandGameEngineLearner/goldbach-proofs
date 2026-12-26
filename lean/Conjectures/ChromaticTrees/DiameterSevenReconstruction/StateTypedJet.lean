import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StarProduct
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateMass

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.StateCrestProduct
/-!
# From equal cut tables to equal products of the irreducible factors

The terminal-label variable is 1+D, and the x variable is 1/T.
Clearing a factor D T^(p+1) at every zero child depends only on
its size, already known from the type list.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side}

lemma regular_product {s t : Side} (hs : 0 < effective s) (ht : 0 < effective t)
    (x z a : ℚ) :
    flipped x z a 0 s * flipped x z a 0 t =
      (positiveMass x z s * positiveMass x z t) *
        terminalMass x z (packet s + packet t) * darkFactors x z a (zeroRows s + zeroRows t) := by
  rw [flipped_regular _ _ _ hs,flipped_regular _ _ _ ht,terminalMass,terminalMass,terminalMass,
    darkFactors,darkFactors,darkFactors,Multiset.map_add,Multiset.map_add,
    Multiset.prod_add,Multiset.prod_add]
  ring

theorem darkFactors_eq (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t)
    (x z a : ℚ) (hx : 0 < x) (hz : 0 < z) (ha : (z-1)*a=1+x) :
    darkFactors x z a (zeroRows s + zeroRows t) = darkFactors x z a (zeroRows u + zeroRows w) := by
  obtain ⟨hu,hw⟩ := (effective_iff m h).mp ⟨hs,ht⟩
  have e := high_product m h x z a ha
  rw [regular_product hs ht,regular_product hu hw,positiveMass_eq _ _ m h,
    positive_packets m h hs ht] at e
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (positiveMass_pos x z hx hz u).ne'
    (positiveMass_pos x z hx hz w).ne') (terminalMass_pos x z hx hz _).ne') e

lemma powers_sample (d v : ℚ) (c : Row) :
    atPair d v (RowRec.product (powers c)) = (c.map fun i => v + (1+d)^i).prod := by
  have e (p : Uni) : atPair d v (C p) = eval d p := eval₂_C _ _
  have f : atPair d v X = v := eval₂_X _ _
  simp [RowRec.product,powers,map_multiset_prod,Multiset.map_map,e,f]

lemma clear_terminals {v : ℚ} (hv : 0 < v) (z : ℚ) (c : Row) :
    (c.map fun i => v+z^i).prod = v^c.card * terminalProd v⁻¹ z c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd]
  | cons i c ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.card_cons,pow_succ,terminalProd,
      terminalProd,Multiset.map_cons,Multiset.prod_cons]
    field_simp

lemma crest_sample {v : ℚ} (hv : 0 < v) {d : ℚ} (hd : 0 < d) (c : Row) :
    atPair d v (crest c) = (d*v^(c.card+1)) *
      darkMass v⁻¹ (1+d) ((1+v⁻¹)/d) c := by
  have e : atPair d v (C X) = d := (eval₂_C _ _).trans (show evalRingHom d X=d from eval_X)
  have f : atPair d v X=v := eval₂_X _ _
  rw [crest,D7.HomRules.map_add,D7.HomRules.map_mul,D7.HomRules.map_mul,D7.HomRules.map_pow,
    D7.HomRules.map_add,D7.HomRules.map_one,e,f,powers_sample,clear_terminals hv,darkMass,pow_succ]
  field_simp
  ring

def crests (l : Multiset Row) := (l.map crest).prod

lemma crests_sample {v : ℚ} (hv : 0 < v) {d : ℚ} (hd : 0 < d) (l : Multiset Row) :
    atPair d v (crests l) =
      ((l.map Multiset.card).map fun n => d*v^(n+1)).prod *
      darkFactors v⁻¹ (1+d) ((1+v⁻¹)/d) l := by
  rw [crests,map_multiset_prod,Multiset.map_map,
    show (atPair d v ∘ crest) =
        fun c => (d*v^(c.card+1))*darkMass v⁻¹ (1+d) ((1+v⁻¹)/d) c from
      funext (crest_sample hv hd),Multiset.prod_map_mul,Multiset.map_map]
  rfl

theorem crests_eq (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t) :
    crests (zeroRows s + zeroRows t) = crests (zeroRows u + zeroRows w) := by
  apply positive_ext
  intro d v hd hv
  have h0 := zero_lt_one.trans hv
  have he : (1+d-1)*((1+v⁻¹)/d) = 1+v⁻¹ := by
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
  have hw := packet_weights m h
  unfold widths at hw
  rw [←Multiset.map_add,←Multiset.map_add] at hw
  rw [crests_sample h0 hd,crests_sample h0 hd,
    hw,darkFactors_eq m h hs ht _ _ _ (inv_pos.mpr h0) (by positivity) he]

end D7.State
end

-- Original module D7.StateDarkRows
/-!
# Zero rows at two positive centres of positive effective degree

The two sides need not both have positive children. A direct terminal
alone gives positive effective degree. No size filters, separation of
neighbouring sizes, or assignment of a row to a side are required.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

lemma crests_injective {l k : Multiset Row}
    (hl : ∀ c ∈ l, validRow c) (hk : ∀ c ∈ k, validRow c) (h : crests l = crests k) :
    l=k := by
  have form {a : Multiset Row} (ha : ∀ c ∈ a, validRow c)
      (p : Bi) (hp : p ∈ a.map crest) : p.Monic ∧ Irreducible p := by
    obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hp
    exact ⟨(crest_monic _).1,crest_irreducible (ha _ hc)⟩
  have e := UniqueFactorizationMonoid.factors_unique
    (fun p hp => (form hl p hp).2) (fun q hq => (form hk q hq).2) (Associated.of_eq h)
  apply Multiset.map_injective crest_injective
  apply Multiset.rel_eq.mp
  exact e.mono fun p hp q hq he =>
    eq_of_monic_of_associated (form hl p hp).1 (form hk q hq).1 he

lemma valid_joint (s t : Side) : ∀ c ∈ zeroRows s + zeroRows t, validRow c :=
  fun _ hc => (Multiset.mem_add.mp hc).elim valid_zero valid_zero

variable {s t u w : Side}

theorem regular_zero_rows (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows w :=
  crests_injective (valid_joint s t) (valid_joint u w) (crests_eq m h hs ht)

theorem regular_pool (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t)
    (hp : positive s + positive t = positive u + positive w) :
    allChildren s t = allChildren u w :=
  combine (regular_zero_rows m h hs ht) hp

theorem regular_no_children (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t)
    (hp : positive s + positive t = 0) :
    allChildren s t = allChildren u w := by
  have e := m.count
  have hw := congrArg Multiset.card (packet_weights m h)
  simp only [allChildren,Multiset.card_add,child_profile] at e
  rw [Multiset.card_add] at hw
  rw [Multiset.card_add] at hw
  have hc := congrArg Multiset.card hp
  rw [Multiset.card_add,Multiset.card_zero] at hc
  apply regular_pool m h hs ht
  rw [hp,eq_comm,←Multiset.card_eq_zero,Multiset.card_add]
  omega

end D7.State
end

-- Original module D7.StateSign
/-!
# A pole test with strict signs

Evaluate at x = -u with 0 < z < 1, 0 < u ≤ 1/2 and uy > 1.
Both contributions of a zero child are strictly negative. In
absolute value its state-1 factor is larger than the state-0
factor and at most twice as large. These uniform inequalities
will prevent a spurious zero in a centre factor.
-/

noncomputable section
namespace D7.State
open D7.Trunk

structure Test (u y z a : ℚ) : Prop where
  pos : 0 < u
  small : u ≤ 1/2
  large : 1 < y
  gap : 1 < u*y
  zpos : 0 < z
  zsmall : z < 1
  bound : u*y ≤ a

variable {u y z a : ℚ}

lemma Test.tip_pos (h : Test u y z a) (j : ℕ) : 0 < 1 + -u*z^j := by
  have hh := mul_le_of_le_one_right h.pos.le (pow_le_one₀ h.zpos.le h.zsmall.le (n:=j))
  linarith [h.small]

lemma Test.terminal_pos (h : Test u y z a) (c : Row) : 0 < terminalProd (-u) z c :=
  rational_prod_pos _ _ fun j _ => h.tip_pos j

lemma Test.terminal_bound (h : Test u y z a) (c : Row) :
    y^c.card * terminalProd (-u) z c ≤ starProd (-u) y z c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,starProd]
  | cons i c ih =>
    have hy := zero_lt_one.trans h.large
    have e : y * (1+ -u*z^i) ≤ y+ -u*z^i := by
      have hh := mul_nonneg (sub_nonneg.mpr h.large.le) (mul_nonneg h.pos.le (pow_nonneg h.zpos.le i))
      linarith
    have ha := mul_pos hy (h.tip_pos i)
    rw [Multiset.card_cons,pow_succ',terminalProd,Multiset.map_cons,Multiset.prod_cons,
      ←terminalProd,starProd,Multiset.map_cons,Multiset.prod_cons,←starProd,mul_mul_mul_comm]
    exact mul_le_mul e ih (mul_pos (pow_pos hy _) (h.terminal_pos _)).le (ha.le.trans e)

def absDark (u y z a k : ℚ) (c : Row) := -darkTerm (-u) (-u) y z (-a) k (-u) c

lemma absDark_eq (k : ℚ) (c : Row) :
    absDark u y z a k c =
      k*((u*y^c.card-1)*terminalProd (-u) z c) + a*starProd (-u) y z c := by
  unfold absDark darkTerm
  ring

lemma Test.child_bound (h : Test u y z a) {c : Row} (hc : 0 < c.card) :
    0 < absDark u y z a 1 c ∧ absDark u y z a 1 c < absDark u y z a y c ∧
    absDark u y z a y c ≤ 2*absDark u y z a 1 c := by
  have hy := zero_lt_one.trans h.large
  have hp := h.terminal_pos c
  have ht := h.terminal_bound c
  have hs := (mul_pos (pow_pos hy c.card) hp).trans_le ht
  have ha := h.gap.trans_le h.bound
  have he : y ≤ y^c.card := by
    simpa only [pow_one] using pow_le_pow_right₀ h.large.le (show 1 ≤ c.card from hc)
  have hb := mul_pos (sub_pos.mpr (h.gap.trans_le (mul_le_mul_of_nonneg_left he h.pos.le))) hp
  have hi := mul_lt_mul_of_pos_right h.large hb
  have hu : y*((u*y^c.card-1)*terminalProd (-u) z c) ≤ a*starProd (-u) y z c := by
    have hw := mul_le_mul h.bound ht (mul_pos (pow_pos hy _) hp).le
      (zero_lt_one.trans ha).le
    linarith [mul_pos hy hp]
  rw [absDark_eq,absDark_eq]
  have hk := mul_pos (zero_lt_one.trans ha) hs
  exact ⟨by linarith,by linarith,by linarith⟩

def absList (u y z a k : ℚ) (s : Side) := ((zeroRows s).map (absDark u y z a k)).prod

lemma Test.list_bound (h : Test u y z a) {s : Side} (hs : zeroRows s ≠ 0) :
    0 < absList u y z a 1 s ∧ absList u y z a 1 s < absList u y z a y s ∧
    absList u y z a y s ≤ 2^(zeroRows s).card * absList u y z a 1 s := by
  have aux (l : Multiset Row) (hc : ∀ c ∈ l, 0 < c.card) :
      0 < (l.map (absDark u y z a 1)).prod ∧
      (l.map (absDark u y z a 1)).prod ≤ (l.map (absDark u y z a y)).prod ∧
      (l.map (absDark u y z a y)).prod ≤ 2^l.card * (l.map (absDark u y z a 1)).prod ∧
      (l ≠ 0 → (l.map (absDark u y z a 1)).prod < (l.map (absDark u y z a y)).prod) := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons c l ih =>
      obtain ⟨p,e,f⟩ := h.child_bound (hc c (Multiset.mem_cons_self _ _))
      obtain ⟨pl,el,fl,_⟩ := ih (fun d hd => hc d (Multiset.mem_cons_of_mem hd))
      have strict := (mul_lt_mul_of_pos_right e pl).trans_le
        (mul_le_mul_of_nonneg_left el (p.trans e).le)
      rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,
        Multiset.card_cons,pow_succ',mul_mul_mul_comm (2:ℚ)]
      exact ⟨mul_pos p pl,strict.le,mul_le_mul f fl (pl.le.trans el)
        (by positivity),fun _ => strict⟩
  obtain ⟨p,_,e,f⟩ := aux (zeroRows s) (fun _ hc => zero_size hc)
  exact ⟨p,f hs,e⟩

end D7.State
end

-- Original module D7.StatePoint
/-!
# Choosing a test point for one specified type

All products u y^i z^j will be integral powers of one common base,
including negative powers. A base larger than every possible product
of the factor-two bounds separates the two signs at affected centres.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def headValue {K : Type} [CommRing K] (x y z g : K) (s : Side) :=
  ((zeroRows s).map (darkTerm x x y z g 1 x)).prod +
    x*y^effective s*z^Trunk.leaves s * ((zeroRows s).map (darkTerm x x y z g y x)).prod

def contrast (u y z : ℚ) (i j : ℕ) := u*y^i*z^j

variable {u y z a R : ℚ}

lemma abs_equation (s : Side) :
    absList u y z a 1 s - contrast u y z (effective s) (Trunk.leaves s) * absList u y z a y s =
      (-1)^(zeroRows s).card * headValue (-u) y z (-a) s := by
  have e (k : ℚ) : absList u y z a k s = (-1)^(zeroRows s).card *
      ((zeroRows s).map (darkTerm (-u) (-u) y z (-a) k (-u))).prod := by
    have he : absDark u y z a k = fun c => (-1) * darkTerm (-u) (-u) y z (-a) k (-u) c :=
      funext fun _ => (neg_one_mul _).symm
    simp only [absList,he,Multiset.prod_map_mul,Multiset.map_const',
      Multiset.prod_replicate]
  rw [e,e,headValue,contrast]
  ring

lemma Test.head_ne (h : Test u y z a) {s : Side} (hs : zeroRows s ≠ 0)
    (hr : 2^(zeroRows s).card < R)
    (he : ∀ i j, 1 ≤ contrast u y z i j ∨ contrast u y z i j * R ≤ 1) :
    headValue (-u) y z (-a) s ≠ 0 := by
  intro hz
  obtain ⟨ha,hb,hc⟩ := h.list_bound hs
  have e := abs_equation (u:=u) (y:=y) (z:=z) (a:=a) s
  rw [hz,mul_zero,sub_eq_zero] at e
  let d := contrast u y z (effective s) (Trunk.leaves s)
  have hd : 0 < d := mul_pos (mul_pos h.pos (pow_pos (zero_lt_one.trans h.large) _))
    (pow_pos h.zpos _)
  rcases he (effective s) (Trunk.leaves s) with hk|hk
  · exact ((hb.trans_le (le_mul_of_one_le_left (ha.trans hb).le hk)).ne e)
  have hq := mul_lt_mul_of_pos_left hr hd
  have lt := mul_lt_mul_of_pos_right (hq.trans_le hk) ha
  rw [mul_assoc,one_mul] at lt
  exact ((lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc hd.le) lt).ne e.symm)

def pointX (R : ℚ) (p : Kind) := (R^p.2)⁻¹
def pointY (R : ℚ) (n : ℕ) (p : Kind) := R^(n*p.2)
def pointZ (R : ℚ) (n : ℕ) (p : Kind) := (R^(n*p.1-1))⁻¹
def pointA (u y z : ℚ) := (1-u)*(y-z)/(1-z)

lemma point_relation (hz : z < 1) : y*(1+ -u) + -pointA u y z =
    z*(1+ -u + -pointA u y z) := by
  unfold pointA
  have h := sub_pos.mpr hz
  field_simp
  ring

lemma test_from (hu : 0 < u) (hu' : u ≤ 1/2) (hy : 1 < y)
    (huy : 1 < u*y) (hz : 0 < z) (hz' : z < 1) :
    Test u y z (pointA u y z) := by
  refine ⟨hu,hu',hy,huy,hz,hz',?_⟩
  rw [pointA,le_div_iff₀ (sub_pos.mpr hz')]
  calc
    _ ≤ (1-u)*y*(1-z) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (zero_lt_one.trans hy).le) (sub_pos.mpr hz').le
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith [mul_pos hz (sub_pos.mpr hy)]

lemma point_test (hr : 2 ≤ R) {n : ℕ} (hn : 2 ≤ n) {p : Kind}
    (hd : 0 < p.1) (hh : 0 < p.2) :
    Test (pointX R p) (pointY R n p) (pointZ R n p)
      (pointA (pointX R p) (pointY R n p) (pointZ R n p)) := by
  have h : 1 < R := by linarith
  have hp := zero_lt_one.trans h
  have h1 : p.2 < n*p.2 := by nlinarith
  have h2 : 1 < n*p.1 := by nlinarith
  unfold pointX pointY pointZ
  apply test_from
  · positivity
  · rw [←one_div,div_le_div_iff₀ (pow_pos hp _) (by norm_num : (0:ℚ)<2),one_mul,one_mul]
    exact hr.trans (by simpa using pow_le_pow_right₀ h.le (show 1 ≤ p.2 from hh))
  · exact one_lt_pow₀ h (by omega)
  · rw [←div_eq_inv_mul,one_lt_div (pow_pos hp _)]
    exact pow_lt_pow_right₀ h h1
  · positivity
  rw [inv_lt_one₀ (pow_pos hp _)]
  exact one_lt_pow₀ h (by omega)

end D7.State
end

-- Original module D7.StateExponent
/-!
# Separating the sampled monomials

The congruence modulo n distinguishes the second coordinates, then
the first coordinates agree by cancellation. No genericity hypothesis
or independent access to the centre types is needed.
-/

noncomputable section
namespace D7.State
open D7.Trunk

lemma powers_gap {r : ℚ} (hr : 1 < r) (m k : ℕ) :
    1 ≤ r^m/r^k ∨ r^m/r^k*r ≤ 1 := by
  have hp := pow_pos (zero_lt_one.trans hr) k
  rcases le_or_gt k m with h|h
  · exact .inl ((one_le_div hp).mpr (pow_le_pow_right₀ hr.le h))
  right
  rw [div_mul_eq_mul_div,←pow_succ,div_le_iff₀ hp,one_mul]
  exact pow_le_pow_right₀ hr.le h

lemma contrast_formula (R : ℚ) (n : ℕ) (p : Kind) (i j : ℕ) :
    contrast (pointX R p) (pointY R n p) (pointZ R n p) i j =
      R^(n*(p.2*i)) / R^(p.2 + (n*p.1-1)*j) := by
  rw [contrast,pointX,pointY,pointZ,div_eq_mul_inv,pow_add,mul_inv_rev,
    inv_pow,←pow_mul,←pow_mul,mul_assoc n]
  ring

lemma point_gap {R : ℚ} (hr : 1 < R) (n : ℕ) (p : Kind) (i j : ℕ) :
    1 ≤ contrast (pointX R p) (pointY R n p) (pointZ R n p) i j ∨
    contrast (pointX R p) (pointY R n p) (pointZ R n p) i j * R ≤ 1 := by
  rw [contrast_formula]
  exact powers_gap hr _ _

lemma exponent_iff {p q : Kind} {n : ℕ}
    (hp : 0 < p.1) (hk : 0 < p.2) (hl : p.2 < n) (hq : q.2 < n) :
    n*(p.2*q.1) = p.2 + (n*p.1-1)*q.2 ↔ q=p := by
  have hn : 1 ≤ n*p.1 := Nat.mul_pos (by omega) hp
  have e : n*p.1*q.2 = (n*p.1-1)*q.2 + q.2 := by
    conv => lhs; arg 1; rw [←Nat.sub_add_cancel hn]
    rw [add_mul,one_mul]
  constructor
  · intro h
    have he : q.2+n*(p.2*q.1) = p.2+n*(p.1*q.2) := by rw [←mul_assoc n p.1]; omega
    have eq := congrArg (· % n) he
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hq,
      Nat.mod_eq_of_lt hl] at eq
    rw [eq,mul_comm p.1] at he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hk
      (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he))) eq
  rintro rfl
  rw [mul_comm q.2 q.1,←mul_assoc]
  omega

lemma point_zero_iff {R : ℚ} (hr : 1 < R) {p q : Kind} {n : ℕ}
    (hp : 0 < p.1) (hk : 0 < p.2) (hl : p.2 < n) (hq : q.2 < n) :
    1 + -pointX R p * pointY R n p ^ q.1 * pointZ R n p ^ q.2 = 0 ↔ q=p := by
  rw [neg_mul,neg_mul,←sub_eq_add_neg,sub_eq_zero,eq_comm,←contrast,
    contrast_formula,div_eq_one_iff_eq (pow_pos (zero_lt_one.trans hr) _).ne',
    (pow_right_strictMono₀ hr).injective.eq_iff,exponent_iff hp hk hl hq]

end D7.State
end

-- Original module D7.StateUnmarked
/-!
# Ordinary factors at v = x

Every positive child contributes its ordinary type factor. A centre
contributes this factor exactly when it has no zero children. The
remaining factor can be tested at a real zero of any one ordinary
type, using the strict sign estimates.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def ordinaryTypes (s : Side) : Multiset Kind :=
  (if zeroRows s = 0 then {centreType s} else 0) + (positive s).map childType

def affected (s : Side) : Multiset Kind :=
  if zeroRows s = 0 then 0 else {centreType s}

lemma type_split (s : Side) :
    ordinaryTypes s + affected s = {centreType s} + (positive s).map childType := by
  by_cases h : zeroRows s = 0 <;> simp [ordinaryTypes,affected,h,add_comm]

lemma positive_interior {s t : Side} (h : bothLit s t) :
    (inner s t).filter (fun p => p.2 ≠ 0) =
      ordinaryTypes s + ordinaryTypes t + (affected s + affected t) := by
  have hf {v : Side} (hv : Trunk.leaves v ≠ 0) :
      (({centreType v} : Multiset Kind).filter fun k => k.2 ≠ 0) = {centreType v} :=
    Multiset.filter_eq_self.mpr (by simp [centreType,hv])
  rw [inner,centres,allChildren,Multiset.map_add,Multiset.filter_add,Multiset.filter_add,
    Multiset.filter_add,hf h.1,hf h.2,positive_types,positive_types, add_add_add_comm (ordinaryTypes s),type_split,type_split]
  ac_rfl

lemma ordinary_positive {s : Side} (hs : Alive s) (hh : Trunk.leaves s ≠ 0)
    {p : Kind} (hp : p ∈ ordinaryTypes s) : 0 < p.1 ∧ 0 < p.2 := by
  rw [ordinaryTypes,Multiset.mem_add] at hp
  rcases hp with hp|hp
  · split at hp
    · rw [Multiset.mem_singleton] at hp
      subst p
      exact ⟨centre_positive hs,Nat.pos_of_ne_zero hh⟩
    simp at hp
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hp
  have h := positive_size ha
  obtain ⟨l,hl,rfl⟩ := Multiset.mem_map.mp ha
  exact ⟨h,Nat.pos_of_ne_zero (Multiset.mem_filter.mp hl).2⟩

variable {K : Type} [CommRing K] (x y z g : K)

def typeFactor (p : Kind) := 1+x*y^p.1*z^p.2
def typeProduct (l : Multiset Kind) := (l.map (typeFactor x y z)).prod
def litTerminals (s : Side) :=
  terminalProd x z (direct s) * ((positive s).map fun a => terminalProd x z a.2).prod

def restValue (s : Side) :=
  litTerminals x z s * (if zeroRows s = 0 then 1 else headValue x y z g s)

lemma lit_decomp (s : Side) :
    terminalProd x z (direct s) * ((positive s).map (litTerm x x y z x)).prod =
      typeProduct x y z ((positive s).map childType) * litTerminals x z s := by
  have e : litTerm x x y z x =
      fun a => typeFactor x y z (childType a) * terminalProd x z a.2 := by
    funext a
    rw [litTerm,typeFactor,childType]
    dsimp
    ring
  rw [e,Multiset.prod_map_mul,typeProduct,Multiset.map_map,litTerminals]
  simp only [Function.comp_def]
  ring

lemma head_singleton {s : Side} (hs : zeroRows s=0) :
    headValue x y z g s = typeFactor x y z (centreType s) := by
  have hw : widths s=0 := by simp [widths,hs]
  have he : effective s = Trunk.degree s := by
    rw [effective,direct_total,hw,Multiset.card_zero]; omega
  simp [headValue,hs,typeFactor,centreType,he,Trunk.degree]

lemma typeProduct_add (l k : Multiset Kind) :
    typeProduct x y z (l+k) = typeProduct x y z l * typeProduct x y z k := by
  simp [typeProduct]

lemma state_decomp (s : Side) :
    leftState x x y z g s + x * rightState x x y z g s =
      typeProduct x y z (ordinaryTypes s) * restValue x y z g s := by
  have e : leftState x x y z g s + x * rightState x x y z g s =
      typeProduct x y z ((positive s).map childType) * litTerminals x z s *
      headValue x y z g s := by
    rw [leftState,rightState,ordinaryTerm,ordinaryTerm,lit_decomp,headValue]
    ring
  rw [e,ordinaryTypes,restValue]
  by_cases h : zeroRows s=0
  · rw [ite_eq_left h,ite_eq_left h,head_singleton x y z g h,typeProduct_add]
    simp [typeProduct]
    ring
  rw [ite_eq_right h,ite_eq_right h,zero_add,mul_assoc]

end D7.State
end

-- Original module D7.StateSample
/-!
# Reading ordinary type multiplicities

Move x transversely to a prescribed zero of its ordinary factor.
The prescribed factors contribute exactly one power of X each, and
the remaining polynomial has nonzero constant coefficient.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable (u y z a : ℚ)

def sampleX : Uni := C (-u) + X
def sampleG : Uni := C (-a) + C ((y-z)/(z-1))*X

lemma sample_rule (h : Test u y z a) (he : y*(1+ -u) + -a = z*(1+ -u + -a)) :
    C y * (1+sampleX u) + sampleG y z a = C z * (1+sampleX u+sampleG y z a) := by
  have hn : z-1 ≠ 0 := sub_ne_zero.mpr h.zsmall.ne
  have hc := congrArg (C : ℚ →+* Uni) he
  have hh := congrArg (C : ℚ →+* Uni) (div_mul_cancel₀ (y-z) hn)
  simp only [map_mul,map_add,map_sub,map_one] at hc hh
  unfold sampleX sampleG
  linear_combination hc - X*hh

lemma sample_rest (s : Side) :
    eval 0 (restValue (sampleX u) (C y) (C z) (sampleG y z a) s) =
      restValue (-u) y z (-a) s := by
  unfold restValue litTerminals headValue darkTerm terminalProd starProd
  split <;> simp [sampleX,sampleG,eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

lemma sample_nonzero (h : Test u y z a) (s : Side) {R : ℚ} (hr : 2^(zeroRows s).card < R)
    (he : ∀ i j, 1 ≤ contrast u y z i j ∨ contrast u y z i j * R ≤ 1) :
    eval 0 (restValue (sampleX u) (C y) (C z) (sampleG y z a) s) ≠ 0 := by
  rw [sample_rest,restValue,litTerminals]
  refine mul_ne_zero (mul_ne_zero (h.terminal_pos _).ne'
    (rational_prod_pos _ _ (fun _ _ => h.terminal_pos _)).ne') ?_
  split
  · exact one_ne_zero
  exact h.head_ne (by assumption) hr he

def sampleProduct (l : Multiset Kind) := typeProduct (sampleX u) (C y) (C z) l

lemma sample_factor {p q : Kind}
    (h : 1 + -u*y^q.1*z^q.2 = 0 ↔ q=p) (hy : 0 < y) (hz : 0 < z) :
    ∃ f : Uni, eval 0 f ≠ 0 ∧
      typeFactor (sampleX u) (C y) (C z) q = X^(if p=q then 1 else 0) * f := by
  by_cases e : p=q
  · refine ⟨C (y^q.1*z^q.2),by rw [eval_C]; positivity,?_⟩
    have he := congrArg (C : ℚ →+* Uni) (h.mpr e.symm)
    simp only [map_add,map_one,map_mul,map_pow,map_zero] at he
    rw [typeFactor,sampleX,ite_eq_left e,pow_one,map_mul,map_pow,map_pow]
    linear_combination he
  refine ⟨typeFactor (sampleX u) (C y) (C z) q,?_,by rw [ite_eq_right e,pow_zero,one_mul]⟩
  simpa only [typeFactor,sampleX,eval_add,eval_mul,eval_pow,eval_one,eval_C,eval_X,add_zero]
    using (mt h.mp (Ne.symm e))

lemma sample_product (l : Multiset Kind) (p : Kind)
    (h : ∀ q ∈ l, 1 + -u*y^q.1*z^q.2 = 0 ↔ q=p) (hy : 0 < y) (hz : 0 < z) :
    ∃ f : Uni, eval 0 f ≠ 0 ∧ sampleProduct u y z l = X^(l.count p) * f := by
  induction l using Multiset.induction_on with
  | empty => exact ⟨1,by simp,by simp [sampleProduct,typeProduct]⟩
  | cons q l ih =>
    obtain ⟨f,hf,ef⟩ := sample_factor u y z (h q (Multiset.mem_cons_self _ _)) hy hz
    obtain ⟨g,hg,eg⟩ := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    refine ⟨f*g,by rw [eval_mul]; exact mul_ne_zero hf hg,?_⟩
    rw [sampleProduct,typeProduct,Multiset.map_cons,Multiset.prod_cons,ef,←typeProduct,
      ←sampleProduct,eg,Multiset.count_cons,pow_add]
    ring

end D7.State
end

-- Original module D7.StateAffected
/-!
# Recovering the affected centre types

The leading-zero test detects ordinary positive vertices, with their
multiplicities. Removing these from the known positive type list on
the twice-pruned tree gives exactly the types of centres having at
least one zero child.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def twoSides (s t : Side) := ordinaryTypes s + ordinaryTypes t

def tested (u y z a : ℚ) (s t : Side) : Uni :=
  scaledCore (n:=2) (sampleX u) (sampleX u) (C y) (C z) (sampleG y z a) s t

lemma tested_order {s t : Side} {u y z a R : ℚ} (h : bothLit s t)
    (hp : Test u y z a) (hs : 2^(zeroRows s).card < R) (ht : 2^(zeroRows t).card < R)
    (hg : ∀ i j, 1 ≤ contrast u y z i j ∨ contrast u y z i j * R ≤ 1)
    {p : Kind} (he : ∀ q ∈ twoSides s t, 1 + -u*y^q.1*z^q.2 = 0 ↔ q=p) :
    ∃ f : Uni, eval 0 f ≠ 0 ∧ tested u y z a s t = X^((twoSides s t).count p) * f := by
  obtain ⟨f,hf,ef⟩ := sample_product u y z _ _ he (zero_lt_one.trans hp.large) hp.zpos
  let w (b : Side) := restValue (sampleX u) (C y) (C z) (sampleG y z a) b
  have e : tested u y z a s t = C y * (sampleProduct u y z (twoSides s t) * (w s*w t)) := by
    rw [tested,positive_centres _ _ _ _ _ h.1 h.2,twoJoin,sampleProduct,twoSides,
      typeProduct_add]
    rw [←add_mul]
    rw [state_decomp,state_decomp]
    unfold w
    ring
  refine ⟨C y * (f * (w s*w t)),?_,?_⟩
  · rw [eval_mul,eval_C,eval_mul,eval_mul]
    exact mul_ne_zero (zero_lt_one.trans hp.large).ne'
      (mul_ne_zero hf (mul_ne_zero (sample_nonzero _ _ _ _ hp s hs hg)
        (sample_nonzero _ _ _ _ hp t ht hg)))
  rw [e,ef]
  ring

lemma twoSides_pos {s t : Side} (hl : Alive s) (hr : Alive t) (h : bothLit s t)
    {p : Kind} (hp : p ∈ twoSides s t) : 0 < p.1 ∧ 0 < p.2 :=
  (Multiset.mem_add.mp hp).elim (ordinary_positive hl h.1) (ordinary_positive hr h.2)

variable {s t u w : Side}

lemma count_type (m : Match s t u w) (h : bothLit s t) (p : Kind) (hp : p ∈ twoSides s t + twoSides u w) :
    (twoSides s t).count p = (twoSides u w).count p := by
  have h' : bothLit u w := (recognize m).mp h
  obtain ⟨hd,hk⟩ := (Multiset.mem_add.mp hp).elim
    (twoSides_pos m.left m.right h) (twoSides_pos m.left' m.right' h')
  let n := ((twoSides s t + twoSides u w).map Prod.snd).sum + 2
  let R : ℚ := 2 + 2^(zeroRows s).card + 2^(zeroRows t).card +
    2^(zeroRows u).card + 2^(zeroRows w).card
  have hn : 2 ≤ n := by unfold n; omega
  have bounds : 2 ≤ R ∧ 2^(zeroRows s).card < R ∧ 2^(zeroRows t).card < R ∧
      2^(zeroRows u).card < R ∧ 2^(zeroRows w).card < R := by
    have p (l : Side) : 0 < (2:ℚ)^(zeroRows l).card := by positivity
    unfold R
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [p s,p t,p u,p w]
  obtain ⟨hr,hs,ht,hu,hw⟩ := bounds
  have gr : 1 < R := by linarith
  have bound (q : Kind) (hq : q ∈ twoSides s t + twoSides u w) : q.2 < n := by
    have e := Multiset.le_sum_of_mem
      (show q.2 ∈ (twoSides s t + twoSides u w).map Prod.snd from
        Multiset.mem_map.mpr ⟨q,hq,rfl⟩)
    unfold n; omega
  have test := point_test hr hn hd hk
  have gap := point_gap gr n p
  obtain ⟨f,hf,ef⟩ := tested_order h test hs ht gap (p:=p)
    (fun q hq => point_zero_iff gr hd hk (bound p hp) (bound q (Multiset.mem_add.mpr (.inl hq))))
  obtain ⟨g,hg,eg⟩ := tested_order h' test hu hw gap (p:=p)
    (fun q hq => point_zero_iff gr hd hk (bound p hp) (bound q (Multiset.mem_add.mpr (.inr hq))))
  have e := m.core _ _ _ _ _ (sample_rule _ _ _ _ test (point_relation test.zsmall))
  unfold tested at ef eg
  rw [ef,eg] at e
  exact le_antisymm (exact_order hg e.symm) (exact_order hf e)

theorem ordinary_eq (m : Match s t u w) (h : bothLit s t) :
    twoSides s t = twoSides u w := by
  apply Multiset.ext.mpr
  intro p
  by_cases hp : p ∈ twoSides s t + twoSides u w
  · exact count_type m h p hp
  rw [Multiset.mem_add,not_or] at hp
  rw [Multiset.count_eq_zero.mpr hp.1,Multiset.count_eq_zero.mpr hp.2]

theorem affected_eq (m : Match s t u w) (h : bothLit s t) :
    affected s + affected t = affected u + affected w := by
  have e := positive_interior h
  have h' : bothLit u w := (recognize m).mp h
  rw [m.interior,positive_interior h',←twoSides,←twoSides,ordinary_eq m h] at e
  exact add_left_cancel e.symm

end D7.State
end

-- Original module D7.StateHeads
/-!
# Centre factors after removing the common ordinary contribution

At v = x all positive terminal factors and the ordinary type factors
are common. If a centre is unaffected, the same identity is used
with its reduced factor equal to one.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def reducedHead {K : Type} [CommRing K] (x y z g : K) (s : Side) :=
  if zeroRows s = 0 then 1 else headValue x y z g s

lemma remove_ordinary {K : Type} [CommRing K] (x y z g : K) {s t : Side} (h : bothLit s t) :
    scaledCore (n:=2) x x y z g s t =
      y * typeProduct x y z (twoSides s t) *
      (litTerminals x z s * litTerminals x z t) *
      (reducedHead x y z g s * reducedHead x y z g t) := by
  rw [positive_centres _ _ _ _ _ h.1 h.2,twoJoin,←add_mul,state_decomp,state_decomp,
    twoSides,typeProduct_add,restValue,restValue,reducedHead,reducedHead]
  ring

lemma terminal_lit (x z : ℚ) (s : Side) :
    litTerminals x z s = terminalMass x z (packet s) := by
  rw [litTerminals,terminalMass,packet,Multiset.map_cons,Multiset.prod_cons,
    Multiset.map_map]
  rfl

lemma terminal_lit_both (x z : ℚ) (s t : Side) :
    litTerminals x z s * litTerminals x z t = terminalMass x z (packet s + packet t) := by
  simp [terminal_lit,terminalMass]

variable {s t u w : Side}

lemma regular_heads (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t)
    (x y z g : ℚ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : y*(1+x)+g = z*(1+x+g)) :
    reducedHead x y z g s * reducedHead x y z g t =
      reducedHead x y z g u * reducedHead x y z g w := by
  have e := m.core x x y z g he
  rw [remove_ordinary _ _ _ _ h,remove_ordinary _ _ _ _ ((recognize m).mp h),
    ordinary_eq m h,terminal_lit_both,terminal_lit_both,positive_packets m h hs ht] at e
  have p : 0 < typeProduct x y z (twoSides u w) :=
    rational_prod_pos _ _ (by intros; unfold typeFactor; positivity)
  exact mul_left_cancel₀ (mul_pos (mul_pos hy p) (terminalMass_pos x z hx hz _)).ne' e

lemma affected_iff (m : Match s t u w) (h : bothLit s t)
    (hs : zeroRows s ≠ 0) (ht : zeroRows t ≠ 0) : zeroRows u ≠ 0 ∧ zeroRows w ≠ 0 := by
  have e := congrArg Multiset.card (affected_eq m h)
  by_cases hu : zeroRows u=0 <;> by_cases hw : zeroRows w=0 <;>
    simp [affected,hs,ht,hu,hw] at e ⊢

theorem affected_centres (m : Match s t u w) (h : bothLit s t)
    (hs : zeroRows s ≠ 0) (ht : zeroRows t ≠ 0) : centres s t = centres u w := by
  obtain ⟨hu,hw⟩ := affected_iff m h hs ht
  simpa [centres,affected,hs,ht,hu,hw] using affected_eq m h

lemma affected_head_identity (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t)
    (ds : zeroRows s ≠ 0) (dt : zeroRows t ≠ 0)
    (x y z g : ℚ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : y*(1+x)+g = z*(1+x+g)) :
    headValue x y z g s * headValue x y z g t =
      headValue x y z g u * headValue x y z g w := by
  obtain ⟨du,dw⟩ := affected_iff m h ds dt
  simpa only [reducedHead,ite_eq_right ds,ite_eq_right dt,ite_eq_right du,ite_eq_right dw] using
    regular_heads m h hs ht x y z g hx hy hz he

end D7.State
end

-- Original module D7.StateBlendRead
noncomputable section
namespace D7.State
open Polynomial D7.Trunk

lemma crests_monic (l : Multiset Row) : (crests l).Monic :=
  monic_multiset_prod_of_monic _ _ fun _ _ => (crest_monic _).1

lemma crest_hit {c : Row} (hc : validRow c) {l : Multiset Row}
    (hl : ∀ d ∈ l, validRow d) (he : crest c ∣ crests l) : c ∈ l := by
  have hp := crest_irreducible hc
  induction l using Multiset.induction_on with
  | empty => exact (hp.prime.not_dvd_one (by simpa [crests] using he)).elim
  | cons d l ih =>
    rw [crests,Multiset.map_cons,Multiset.prod_cons,←crests] at he
    rcases hp.prime.dvd_or_dvd he with hd|ht
    · have hk := hp.associated_of_dvd (crest_irreducible (hl d (Multiset.mem_cons_self _ _))) hd
      have e := crest_injective (eq_of_monic_of_associated (crest_monic c).1 (crest_monic d).1 hk)
      exact Multiset.mem_cons.mpr (.inl e)
    exact Multiset.mem_cons_of_mem (ih (fun i hi => hl i (Multiset.mem_cons_of_mem hi)) ht)

structure Matched (s u : Side) : Prop where
  head : Trunk.leaves s = Trunk.leaves u
  rate : effective s = effective u
  dark : zeroRows s = zeroRows u

end D7.State
end

-- Original module D7.StateSingle
/-!
# One affected centre and the empty zero forest

The affected type identifies the only nontrivial head. The normal
star product then gives its zero rows, even if one centre has
effective degree zero.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u w : Side}

lemma Matched.centre (m : Matched s u) : centreType s = centreType u := by
  refine Prod.ext ?_ m.head
  change Trunk.degree s = Trunk.degree u
  have e := m.rate
  unfold effective at e
  rw [direct_total,direct_total,zero_widths,zero_widths,m.dark]
  omega

lemma match_of_type {s u : Side} (h : centreType s = centreType u)
    (hd : zeroRows s = zeroRows u) : Matched s u := by
  have e : Trunk.degree s = Trunk.degree u := congrArg Prod.fst h
  rw [direct_total,direct_total,zero_widths,zero_widths,hd] at e
  exact ⟨congrArg Prod.snd h,by unfold effective; omega,hd⟩

lemma no_affects (m : Match s t u w) (h : bothLit s t)
    (hs : zeroRows s=0) (ht : zeroRows t=0) : zeroRows u=0 ∧ zeroRows w=0 := by
  have e := packet_weights m h
  have a := congrArg Multiset.card e
  simp [widths,hs,ht] at a
  exact ⟨Multiset.card_eq_zero.mp (by omega),Multiset.card_eq_zero.mp (by omega)⟩

lemma single_affect (m : Match s t u w) (h : bothLit s t)
    (hs : zeroRows s ≠ 0) (ht : zeroRows t = 0) :
    (centreType s = centreType u ∧ zeroRows w = 0) ∨
    (centreType s = centreType w ∧ zeroRows u = 0) := by
  have e := affected_eq m h
  by_cases hu : zeroRows u=0 <;> by_cases hw : zeroRows w=0 <;>
    simp [affected,hs,ht,hu,hw] at e ⊢
  · exact e
  · exact e

lemma F_empty (d : ℕ) :
    RowRec.F d RowRec.curve 0 = 1 := by
  have e : RowRec.full RowRec.curve 0 = 1 := by simp [RowRec.full,RowRec.product]
  rw [RowRec.F,e,RowRec.transform_apply]
  rw [Polynomial.sum_def,Finset.sum_eq_single_of_mem 0 (by simp [Polynomial.mem_support_iff])]
  · simp [RowRec.rising]
  intro i _ hi
  simp [Polynomial.coeff_one,hi]

lemma single_read (m : Match s t u w) (h : bothLit s t)
    (ht : zeroRows t=0) (hw : zeroRows w=0) (e : centreType s=centreType u) :
    Matched s u := by
  have hd : Trunk.leaves s = Trunk.leaves u := congrArg Prod.snd e
  obtain ⟨hu,hv⟩ := (recognize m).mp h
  have f := Hub.positive_product RowRec.curve m h.1 h.2 hu hv
  rw [ht,hw,F_empty,F_empty,mul_one,mul_one,hd] at f
  exact match_of_type e (RowRec.known_head _ f)

theorem single_match (m : Match s t u w) (h : bothLit s t)
    (hs : zeroRows s ≠ 0) (ht : zeroRows t = 0) :
    (Matched s u ∧ zeroRows w = 0) ∨ (Matched s w ∧ zeroRows u = 0) := by
  rcases single_affect m h hs ht with ⟨e,k⟩|⟨e,k⟩
  · exact .inl ⟨single_read m h ht k e,k⟩
  exact .inr ⟨single_read (Zero.exchange_right m) h ht k e,k⟩

lemma single_rows (m : Match s t u w) (h : bothLit s t)
    (hs : zeroRows s ≠ 0) (ht : zeroRows t = 0) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows w := by
  rcases single_match m h hs ht with ⟨e,k⟩|⟨e,k⟩
  · rw [ht,e.dark,k]
  rw [ht,e.dark,k,zero_add,add_zero]

theorem zero_rows_except_bare (m : Match s t u w) (h : bothLit s t)
    (hc : zeroRows s ≠ 0 → zeroRows t ≠ 0 → 0 < effective s ∧ 0 < effective t) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows w := by
  by_cases hs : zeroRows s=0
  · by_cases ht : zeroRows t=0
    · obtain ⟨hu,hw⟩ := no_affects m h hs ht
      rw [hs,ht,hu,hw]
    rw [add_comm]
    exact single_rows (Zero.exchange_left m) ⟨h.2,h.1⟩ ht hs
  by_cases ht : zeroRows t=0
  · exact single_rows m h hs ht
  exact regular_zero_rows m h (hc hs ht).1 (hc hs ht).2

end D7.State
end

-- Original module D7.StateEncoded
/-!
# Encoding core types in a single exponent

With no zero vertices, substitute z=t and y=t^m. A type (d,h)
then has exponent md+h. After a transverse variation of v, the
normalized linear coefficient is the sum over edges of products
of the endpoint chances, just as on the original tree.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def encodeType (m : ℕ) (p : Kind) := m*p.1+p.2

def encodedBranch (m : ℕ) (i : ℕ) (j : Tag) : EdgeList :=
  ends i (encodeType m (childType j)) ::ₘ j.2.map (ends (encodeType m (childType j)))

def encodedSide (m : ℕ) (s : Side) : EdgeList :=
  let i := encodeType m (centreType s)
  (direct s).map (ends i) + ((positive s).map (encodedBranch m i)).sum

def encodedEdges (m : ℕ) (s t : Side) :=
  ends (encodeType m (centreType s)) (encodeType m (centreType t)) ::ₘ
    (encodedSide m s + encodedSide m t)

def freeSide (s : Side) : Prop := Trunk.leaves s ≠ 0 ∧ zeroRows s=0

lemma encode_power (z : ℚ) (m : ℕ) (p : Kind) :
    (z^m)^p.1 * z^p.2 = z^encodeType m p := by
  rw [encodeType,pow_add,pow_mul]

lemma free_degree {s : Side} (h : freeSide s) : effective s = Trunk.degree s := by
  have hw : widths s=0 := by simp [widths,h.2]
  rw [effective,direct_total,hw,Multiset.card_zero]
  omega

lemma encoded_ordered (m : ℕ) (s t : Side) : ordered (encodedEdges m s t) := by
  have h (c : Row) (i : ℕ) : ordered (c.map (ends i)) := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hp
    exact ends_le _ _
  have e (a : Side) : ordered (encodedSide m a) := by
    intro p hp
    simp only [encodedSide,Multiset.mem_add,in_sum_map] at hp
    rcases hp with hp|⟨j,_,hp⟩
    · exact h _ _ _ hp
    rw [encodedBranch,Multiset.mem_cons] at hp
    rcases hp with rfl|hp
    · exact ends_le _ _
    exact h _ _ _ hp
  intro p hp
  rw [encodedEdges,Multiset.mem_cons,Multiset.mem_add] at hp
  rcases hp with rfl|hp|hp
  · exact ends_le _ _
  · exact e _ _ hp
  exact e _ _ hp

variable (x z : ℚ) (m : ℕ)

def chanceSum (c : Row) := (c.map (chance x z)).sum
def branchChance (j : Tag) := chance x z (encodeType m (childType j))
def insideScore (j : Tag) := branchChance x z m j * chanceSum x z j.2
def firstCost (s : Side) := ((positive s).map (insideScore x z m)).sum
def secondCost (s : Side) := chanceSum x z (direct s) +
  ((positive s).map (branchChance x z m)).sum

lemma attached_cost (c : Row) (i : ℕ) :
    edgeSum x z (c.map (ends i)) = chance x z i * chanceSum x z c := by
  simp only [edgeSum,Multiset.map_map,Function.comp_def,ends_score,
    Multiset.sum_map_mul_left,chanceSum]

lemma encoded_cost (s : Side) :
    edgeSum x z (encodedSide m s) = firstCost x z m s +
      chance x z (encodeType m (centreType s)) * secondCost x z m s := by
  rw [encodedSide,edgeSum_add,attached_cost,firstCost,secondCost]
  generalize positive s = l
  induction l using Multiset.induction_on with
  | empty => simp [edgeSum]
  | cons j l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,edgeSum_add,encodedBranch,
      edgeSum_cons,attached_cost,insideScore,branchChance]
    linear_combination ih

end D7.State
end

-- Original module D7.StateTransverse
/-!
# Transverse weights on positive branches

Each terminal contributes an independent Bernoulli factor. The
derivatives when a parent is unselected or selected differ by the
chance of selection at the root of the branch.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (x z : ℚ) (m : ℕ)

def branchMass (j : Tag) :=
  (1+x*z^encodeType m (childType j)) * terminalProd x z j.2

def sideMass (s : Side) :=
  terminalProd x z (direct s) * ((positive s).map (branchMass x z m)).prod

lemma terminal_fixed (c : Row) :
    terminalProd (fixed x) (fixed z) c = flow (terminalProd x z c) 0 := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,flow_one]
  | cons i c ih =>
    have h : 1+fixed x * fixed z ^ i = fixed (1+x*z^i) := by
      rw [fixed_pow,fixed_mul,←fixed_one,fixed_add]
    simp only [terminalProd,Multiset.map_cons,Multiset.prod_cons] at ih ⊢
    rw [h,ih,fixed,flow_mul,zero_add]

variable {x z}

lemma terminal_shift (hx : 0 < x) (hz : 0 < z) (c : Row) :
    terminalProd (flow x 1) (fixed z) c = flow (terminalProd x z c) (chanceSum x z c) := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,chanceSum,flow_one]
  | cons i c ih =>
    have h : 1 + flow x 1 * fixed z ^ i = flow (1+x*z^i) (chance x z i) := by
      have hi : 1+x*z^i ≠ 0 := by positivity
      rw [fixed_pow,fixed,flow_mul,←flow_one,add_zero]
      simpa [chance] using flow_add 1 (x*z^i) 0 1 hi
    simp only [terminalProd,chanceSum,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons] at ih ⊢
    rw [h,ih,flow_mul]

lemma branch_shift (hx : 0 < x) (hz : 0 < z) (j : Tag) (a : ℚ) :
    litTerm (fixed x) (flow x 1) (fixed (z^m)) (fixed z) (flow x a) j =
      flow (branchMass x z m j) (insideScore x z m j + branchChance x z m j * a) := by
  let d := encodeType m (childType j)
  have he : (z^m)^j.2.card * z^j.1 = z^d := encode_power z m (childType j)
  have hn : 1+x*z^d ≠ 0 := by positivity
  rw [litTerm,terminal_fixed,terminal_shift hx hz,fixed_pow,fixed_pow,fixed]
  rw [fixed,flow_mul,flow_mul,flow_mul,add_zero,add_zero,mul_assoc x,he]
  rw [show a+chanceSum x z j.2 = 0+(a+chanceSum x z j.2) by ring,flow_add _ _ _ _ hn]
  unfold branchMass insideScore branchChance chance d
  congr 1
  ring

lemma side_pos (hx : 0 < x) (hz : 0 < z) (s : Side) : 0 < sideMass x z m s := by
  have h (c : Row) : 0 < terminalProd x z c := rational_prod_pos _ _ (by intros; positivity)
  exact mul_pos (h _) (rational_prod_pos _ _ fun _ _ => mul_pos (by positivity) (h _))

lemma side_shift (hx : 0 < x) (hz : 0 < z) (s : Side) (a : ℚ) :
    ((positive s).map (litTerm (fixed x) (flow x 1) (fixed (z^m)) (fixed z) (flow x a))).prod =
      flow ((positive s).map (branchMass x z m)).prod
        (firstCost x z m s + ((positive s).map (branchChance x z m)).sum * a) := by
  rw [funext (fun j => branch_shift m hx hz j a),flow_prod,Multiset.sum_map_add,
    Multiset.sum_map_mul_right,firstCost]

def weightedPair (z : ℚ) (m : ℕ) (s : Side) (L R : Jet) (x : ℚ) : Prop :=
  L = flow (sideMass x z m s) (firstCost x z m s) ∧
  R = flow (z^encodeType m (centreType s) * sideMass x z m s)
    (firstCost x z m s+secondCost x z m s)

lemma free_shift (hx : 0 < x) (hz : 0 < z) {s : Side} (hs : freeSide s) (g : Jet) :
    weightedPair z m s (leftState (fixed x) (flow x 1) (fixed (z^m)) (fixed z) g s)
      (rightState (fixed x) (flow x 1) (fixed (z^m)) (fixed z) g s) x := by
  have he : (z^m)^effective s * z^Trunk.leaves s = z^encodeType m (centreType s) := by
    rw [free_degree hs]
    exact encode_power z m (centreType s)
  simp only [weightedPair,leftState,rightState,ordinaryTerm,hs.2,Multiset.map_zero,
    Multiset.prod_zero,mul_one]
  constructor
  · have h := side_shift m hx hz s 0
    rw [←show fixed x = flow x 0 from rfl] at h
    rw [terminal_fixed,h,flow_mul,mul_zero,add_zero,zero_add,sideMass]
  rw [terminal_shift hx hz,side_shift m hx hz s 1,fixed_pow,fixed_pow,fixed_mul,
    he,fixed,flow_mul,flow_mul,zero_add,mul_one,sideMass,secondCost]
  congr 1
  ring

end D7.State
end

-- Original module D7.StateTypedJet
/-!
# Endpoint degrees and leaf labels for a wholly positive core

The encoded edge score is obtained using the transverse variation
at v=x. Formal specialization to dual numbers is justified by first
moving in an ordinary polynomial ring.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {x z : ℚ} (m : ℕ) {s t u w : Side}

def fullMass (x z : ℚ) (m : ℕ) (s : Side) :=
  (1+x*z^encodeType m (centreType s)) * sideMass x z m s

lemma shifted_input (hx : 0 < x) (hz : 0 < z) {L R : Jet}
    (h : weightedPair z m s L R x) (r : ℚ) :
    L + flow x r * R =
      flow (fullMass x z m s)
        (edgeSum x z (encodedSide m s) + chance x z (encodeType m (centreType s)) * r) := by
  have hn : 1+x*z^encodeType m (centreType s) ≠ 0 := by positivity
  rw [h.1,h.2,flow_mul,←mul_assoc x,
    show r+(firstCost x z m s+secondCost x z m s) =
      firstCost x z m s+(secondCost x z m s+r) by ring,flow_add _ _ _ _ hn,
    fullMass,encoded_cost,chance]
  congr 1
  ring

lemma shifted_join (hx : 0 < x) (hz : 0 < z) {L R P Q : Jet}
    (h : weightedPair z m s L R x) (k : weightedPair z m t P Q x) :
    twoJoin (fixed x) (flow x 1) (fixed (z^m)) L R P Q =
      flow (z^m*(fullMass x z m s * fullMass x z m t))
        (edgeSum x z (encodedEdges m s t)) := by
  have p := shifted_input m hx hz k 0
  rw [←show fixed x = flow x 0 from rfl,mul_zero,add_zero] at p
  have q := shifted_input m hx hz k 1
  rw [mul_one] at q
  have e : fixed x * R *
      flow (fullMass x z m t)
        (edgeSum x z (encodedSide m t) + chance x z (encodeType m (centreType t))) =
      flow x (chance x z (encodeType m (centreType t))) * R *
        flow (fullMass x z m t) (edgeSum x z (encodedSide m t)) := by
    rw [mul_comm (fixed x),mul_comm (flow x _),mul_assoc,mul_assoc R,fixed,
      flow_mul,flow_mul,zero_add,add_comm]
  rw [twoJoin,p,q,e,←add_mul,shifted_input m hx hz h,fixed,flow_mul,flow_mul,zero_add,
    encodedEdges,edgeSum_cons,edgeSum_add]
  congr 1
  ring

lemma shifted_core (hx : 0 < x) (hz : 0 < z) (hs : freeSide s) (ht : freeSide t) (g : Jet) :
    ∃ v : ℚ, 0 < v ∧
      scaledCore (n:=2) (fixed x) (flow x 1) (fixed (z^m)) (fixed z) g s t =
        flow v (edgeSum x z (encodedEdges m s t)) := by
  rw [positive_centres _ _ _ _ _ hs.1 ht.1]
  have e (r : Side) : 0 < fullMass x z m r :=
    mul_pos (by positivity) (side_pos m hx hz _)
  exact ⟨_,mul_pos (pow_pos hz _) (mul_pos (e s) (e t)),
    shifted_join m hx hz (free_shift m hx hz hs g) (free_shift m hx hz ht g)⟩

def transverse : Uni →+* Jet :=
  eval₂RingHom (TrivSqZeroExt.inlHom ℚ ℚ) tick

lemma transverse_C (q : ℚ) : transverse (C q) = fixed q := by
  change eval₂ _ _ _ = _
  rw [eval₂_C]
  apply TrivSqZeroExt.ext
  · rfl
  rw [fixed_snd]; rfl

lemma transverse_v (q : ℚ) : transverse (C q * (1+X)) = flow q 1 := by
  have e : transverse X = tick := eval₂_X _ _
  rw [D7.HomRules.map_mul,D7.HomRules.map_add,D7.HomRules.map_one,e,transverse_C]
  apply TrivSqZeroExt.ext
  · simp [fixed_fst,tick_fst,flow_fst]
  simp only [DualNumber.snd_mul,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_one,
    tick_snd,fixed_snd,fixed_fst,flow_snd,zero_mul,zero_add,add_zero]

lemma encoded_variation (e : Match s t u w) (hs : freeSide s) (ht : freeSide t)
    (hu : freeSide u) (hw : freeSide w) (hx : 0 < x) (hz : 0 < z) (hn : z ≠ 1) :
    edgeSum x z (encodedEdges m s t) = edgeSum x z (encodedEdges m u w) := by
  let v := C x * (1+X)
  let g := (C (z^m)*(1+v)-C z*(1+C x))*C ((z-1)⁻¹)
  have he : C (z^m)*(1+v)+g = C z*(1+C x+g) := by
    have h := congrArg (C : ℚ →+* Uni) (mul_inv_cancel₀ (sub_ne_zero.mpr hn))
    rw [map_mul,map_sub,map_one] at h
    unfold g
    linear_combination -(C (z^m)*(1+v)-C z*(1+C x))*h
  have eq := congrArg transverse (e.core _ _ _ _ _ he)
  unfold v at eq
  rw [map_scaledCore transverse _ _ _ _ g (n:=2) s t,
    map_scaledCore transverse _ _ _ _ g (n:=2) u w,transverse_C,transverse_C,transverse_C,
    transverse_v] at eq
  obtain ⟨p,hp,a⟩ := shifted_core m hx hz hs ht (transverse g)
  obtain ⟨q,_,b⟩ := shifted_core m hx hz hu hw (transverse g)
  rw [a,b] at eq
  exact flow_inj hp eq

end D7.State
end
