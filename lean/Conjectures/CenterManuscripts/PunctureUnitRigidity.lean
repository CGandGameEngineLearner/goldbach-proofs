import Mathlib

/-! Prime orbits of punctures, integral multiplicities and second jets. -/

noncomputable section
open Polynomial Finset

namespace PrimeOrbits
variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E]

def moment (S : Finset E) (m : E → ℤ) (k : ℕ) := ∑ x ∈ S, (m x:E)*x^k

lemma transport (S : Finset E) (m : E → ℤ) {N k : ℕ} (hn : 0 < N)
    (h : ∀ x ∈ S, m x ≠ 0 → x^N = 1) (hk : k.Coprime N) :
    moment S m 1 = 0 ↔ moment S m k = 0 := by
  let _ : NeZero N := ⟨hn.ne'⟩
  let _ : NeZero (N:E) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E N
  have aux (x : E) : ∃ i : ℕ, x ∈ S → m x ≠ 0 → z^i=x := by
    by_cases a : x ∈ S ∧ m x ≠ 0
    · obtain ⟨i,_,e⟩ := hz.eq_pow_of_pow_eq_one (h x a.1 a.2)
      exact ⟨i,fun _ _ => e⟩
    exact ⟨0,fun c d => (a ⟨c,d⟩).elim⟩
  choose r hr using aux
  let f : Polynomial ℚ := ∑ x ∈ S, C (m x:ℚ)*X^(r x)
  have ev (j : ℕ) : aeval (z^j) f = moment S m j := by
    unfold f moment
    rw [map_sum]
    refine sum_congr rfl fun x hx => ?_
    by_cases d : m x = 0
    · simp [d]
    simp [← pow_mul,mul_comm j (r x),pow_mul z (r x),hr x hx d]
  have irr := cyclotomic.irreducible_rat hn
  rw [← ev,← ev,pow_one,← minpoly.dvd_iff,← minpoly.dvd_iff,
    ← hz.minpoly_eq_cyclotomic_of_irreducible irr,
    ← (hz.pow_of_coprime k hk).minpoly_eq_cyclotomic_of_irreducible irr]

def narrow (B : Finset ℕ) (x : E) := x = 1 ∨ ∃ p ∈ B, x^p = 1

omit [CharZero E] [IsAlgClosed E] in
lemma annihilate {B : Finset ℕ} {x : E} (h : narrow B x) : x^(∏ p ∈ B,p) = 1 := by
  rcases h with h|⟨p,hp,e⟩
  · simp [h]
  obtain ⟨k,hk⟩ := dvd_prod_of_mem (fun p : ℕ => p) hp
  rw [hk,pow_mul,e,one_pow]

lemma same_moments (S : Finset E) {B : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hn : p ∉ B) (hb : ∀ q ∈ B, Nat.Prime q)
    (cover : nthRootsFinset p (1:E) ⊆ S) (m : E → ℤ)
    (hs : ∀ x ∈ S, m x ≠ 0 → narrow (insert p B) x)
    (hm : moment S m 1 = 0) (j : ℕ) (hj : 0 < j) (jl : j < p) :
    moment (nthRootsFinset p (1:E)) m j = moment (nthRootsFinset p (1:E)) m 1 := by
  classical
  let M := ∏ q ∈ B,q
  have cp : p.Coprime M := Nat.coprime_prod_right_iff.mpr (by
    intro q hq
    exact (Nat.coprime_primes hp (hb q hq)).mpr (by rintro rfl;contradiction))
  obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder cp j 1
  have c : k.Coprime (∏ q ∈ insert p B,q) := by
    rw [prod_insert hn]
    apply Nat.Coprime.mul_right
    · have h := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj jl)).symm
      exact hk.gcd_eq.trans h
    exact hk'.gcd_eq.trans (Nat.coprime_one_left _)
  have ne : 0 < ∏ q ∈ insert p B,q := by
    rw [prod_insert hn]
    exact mul_pos hp.pos (Finset.prod_pos fun q hq => (hb q hq).pos)
  have h := (transport S m ne (fun x hx dx => annihilate (hs x hx dx)) c).mp hm
  let R := nthRootsFinset p (1:E)
  have eq : moment S m k - moment S m 1 = moment R m j - moment R m 1 := by
    unfold moment
    rw [← sum_sub_distrib,← sum_sub_distrib]
    have dis := Finset.sdiff_disjoint (s := R) (t := S)
    rw [← Finset.sdiff_union_of_subset cover,Finset.sum_union dis]
    rw [show ∑ x ∈ S \ R, ((m x:E)*x^k-(m x:E)*x^1) = 0 by
      apply sum_eq_zero
      intro x hx
      obtain ⟨u,v⟩ := mem_sdiff.mp hx
      by_cases dm : m x = 0
      · simp [dm]
      have t : narrow B x := by
        rcases hs x u dm with e|⟨q,hq,e⟩
        · exact Or.inl e
        rcases mem_insert.mp hq with rfl|hq
        · exact (v ((mem_nthRootsFinset hp.pos _).mpr e)).elim
        exact Or.inr ⟨q,hq,e⟩
      rw [pow_eq_pow_of_modEq hk' (annihilate t),sub_self],zero_add]
    exact sum_congr rfl fun x hx => by rw [pow_eq_pow_of_modEq hk ((mem_nthRootsFinset hp.pos _).mp hx)]
  exact sub_eq_zero.mp (by rw [← eq,h,hm,sub_self])

omit [CharZero E] [IsAlgClosed E] in
lemma geovan {x : E} {p : ℕ} (h : x^p=1) (e : x ≠ 1) :
    ∑ j ∈ range p, x^j = 0 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr e)
  rw [geom_sum_mul, h, sub_self,zero_mul]

omit [IsAlgClosed E] [CharZero E] in
lemma fourier {R : Finset E} {m : E → ℤ} {p : ℕ} (hp : 0 < p)
    (hR : ∀ x ∈ R, x^p=1)
    (H : ∀ j : ℕ, 0 < j → j < p → moment R m j = moment R m 1)
    (a : E) (ha : a ∈ R) (a1 : a ≠ 1) :
    (m a:E)*p = moment R m 0 - moment R m 1 := by
  have ap := hR a ha
  have a0 : a ≠ 0 := fun h => by rw [h,zero_pow hp.ne'] at ap;exact zero_ne_one ap
  have van (b : E) (hb : b ∈ R) (ba : b ≠ a) : ∑ j ∈ range p, (b/a)^j = 0 :=
    geovan (by rw [div_pow,hR b hb,ap,div_one]) (mt (div_eq_one_iff_eq a0).mp ba)
  calc
    _ = ∑ b ∈ R, (m b:E)*(∑ j ∈ range p, (b/a)^j) := by
      rw [sum_eq_single_of_mem a ha (fun b hb ba => by rw [van b hb ba,mul_zero])]
      simp [div_self a0]
    _ = ∑ j ∈ range p, moment R m j * (a⁻¹)^j := by
      simp only [mul_sum,moment,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by
        rw [div_eq_mul_inv,mul_pow,mul_assoc]
    _ = ∑ j ∈ range p, (moment R m j - moment R m 1) * (a⁻¹)^j := by
      simp only [sub_mul,sum_sub_distrib,← mul_sum,
        geovan (show (a⁻¹)^p=1 by rw [inv_pow,ap,inv_one]) (by simpa using a1),
        mul_zero,sub_zero]
    _ = _ := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hp)]
      · simp
      · intro j hj ej
        rw [H j (Nat.pos_of_ne_zero ej) (mem_range.mp hj),sub_self,zero_mul]

lemma trace_zero {p : ℕ} (hp : Nat.Prime p) :
    ∑ x ∈ nthRootsFinset p (1:E), x = 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (p:E) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E p
  rw [← hz.geom_sum_eq_zero hp.one_lt]
  symm
  refine sum_nbij (fun i => z^i) (fun i _ => (mem_nthRootsFinset hp.pos _).mpr ?_)
    ?_ ?_ (fun _ _ => rfl)
  · rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  · exact fun i hi j hj e => hz.pow_inj (mem_range.mp hi) (mem_range.mp hj) e
  · intro x hx
    obtain ⟨i,hi,ei⟩ := hz.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hp.pos _).mp hx)
    exact ⟨i,mem_range.mpr hi,ei⟩

theorem uniform (S : Finset E) {B : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hn : p ∉ B) (hb : ∀ q ∈ B, Nat.Prime q)
    (cover : nthRootsFinset p (1:E) ⊆ S) (m : E → ℤ)
    (hs : ∀ x ∈ S, m x ≠ 0 → narrow (insert p B) x)
    (hm : moment S m 1 = 0) :
    ∃ c : ℤ, ∀ x ∈ nthRootsFinset p (1:E), x ≠ 1 → m x = c := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (p:E) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E p
  have eq := fourier hp.pos (fun x hx => (mem_nthRootsFinset hp.pos _).mp hx)
    (same_moments S hp hn hb cover m hs hm)
  refine ⟨m z,fun x hx e => ?_⟩
  have h := (eq x hx e).trans (eq z (hz.mem_nthRootsFinset hp.pos) (hz.ne_one hp.one_lt)).symm
  exact Int.cast_injective (α:=E) (mul_right_cancel₀ (NeZero.ne _) h)

def tile (S : Finset E) (m : E → ℤ) (t : RatFunc E) :=
  ∏ x ∈ S, (1-RatFunc.C x*t)^(m x)

lemma orbit_product {p : ℕ} (hp : 0 < p) (t : RatFunc E) (ht : t ≠ 0) :
    ∏ x ∈ nthRootsFinset p (1:E), (1-RatFunc.C x*t) = 1-t^p := by
  classical
  let f : Polynomial E := X^p-C 1
  have hd : f.natDegree = p := natDegree_X_pow_sub_C ..
  have nd : f.roots.Nodup := nodup_roots
    (separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hp.ne') one_ne_zero)
  have eq : f = ∏ x ∈ nthRootsFinset p (1:E), (X-C x) := by
    rw [nthRootsFinset_def,prod_eq_multiset_prod,Multiset.toFinset_val]
    change f = (f.roots.dedup.map _).prod
    rw [nd.dedup]
    exact (IsAlgClosed.splits _).eq_prod_roots_of_monic (monic_X_pow_sub_C _ hp.ne')
  have card : (nthRootsFinset p (1:E)).card = p := by
    rw [nthRootsFinset_def]
    change f.roots.toFinset.card = p
    rw [Multiset.toFinset_card_of_nodup nd,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,hd]
  have ev := congrArg (aeval t⁻¹) eq
  change aeval t⁻¹ (X^p-C (1:E)) = _ at ev
  simp only [map_sub,map_pow,aeval_X,aeval_C,map_one,map_prod,RatFunc.algebraMap_eq_C] at ev
  calc
    _ = ∏ x ∈ nthRootsFinset p (1:E), ((t⁻¹-RatFunc.C x)*t) := by
      refine prod_congr rfl fun x _ => ?_
      rw [sub_mul,inv_mul_cancel₀ ht]
    _ = _ := by
      rw [prod_mul_distrib,← ev,prod_const,card,sub_mul,inv_pow,inv_mul_cancel₀ (pow_ne_zero p ht),one_mul]

theorem decompose (S : Finset E) (t : RatFunc E) (ht : t ≠ 0)
    (nz : ∀ x : E, 1-RatFunc.C x*t ≠ 0)
    (B : Finset ℕ) (hb : ∀ q ∈ B, Nat.Prime q)
    (cover : ∀ p ∈ B, nthRootsFinset p (1:E) ⊆ S) (m : E → ℤ)
    (hs : ∀ x ∈ S, m x ≠ 0 → narrow B x)
    (hm : moment S m 1 = 0) :
    ∃ a : ℕ → ℤ, tile S m t = ∏ p ∈ B, (1-t^p)^(a p) := by
  classical
  induction B using Finset.induction_on generalizing m with
  | empty =>
    have zero (x : E) (hx : x ∈ S) (e : x ≠ 1) : m x = 0 := by
      by_contra h;simpa [narrow,e] using hs x hx h
    refine ⟨0,?_⟩
    rw [prod_empty]
    refine prod_eq_one fun x hx => ?_
    have mx : m x = 0 := by
      by_cases e : x = 1
      · subst x
        unfold moment at hm
        rw [sum_eq_single_of_mem 1 hx (fun b hb h => by rw [zero b hb h,Int.cast_zero,zero_mul])] at hm
        simpa using hm
      exact zero _ hx e
    rw [mx,zpow_zero]
  | @insert p B hn ih =>
    have hp := hb p (mem_insert_self p B)
    have hB : ∀ q ∈ B, Nat.Prime q := fun q h => hb q (mem_insert_of_mem h)
    have hR := cover p (mem_insert_self p B)
    let R := nthRootsFinset p (1:E)
    obtain ⟨c,hc⟩ := uniform S hp hn hB hR m hs hm
    let m' := fun x => m x - (if x ∈ R then c else 0)
    have sub (x : E) (hx : x ∈ S) (dx : m' x ≠ 0) : narrow B x := by
      by_cases z : x = 1
      · exact Or.inl z
      by_cases hr : x ∈ R
      · exact (dx (by simp [m',hr,hc x hr z])).elim
      have hm' : m x ≠ 0 := by simpa [m',hr] using dx
      rcases hs x hx hm' with e|⟨q,hq,e⟩
      · contradiction
      rcases mem_insert.mp hq with rfl|hq
      · exact (hr ((mem_nthRootsFinset hp.pos _).mpr e)).elim
      exact Or.inr ⟨q,hq,e⟩
    have sm : moment S m' 1 = 0 := by
      unfold moment at hm ⊢
      simp only [m',Int.cast_sub,sub_mul,sum_sub_distrib,Int.cast_ite,Int.cast_zero,
        ite_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr hR,pow_one,R]
      simp only [pow_one] at hm
      rw [hm,← Finset.mul_sum,trace_zero hp,mul_zero,sub_zero]
    obtain ⟨a,ha⟩ := ih hB (fun q h => cover q (mem_insert_of_mem h)) m' sub sm
    refine ⟨Function.update a p c,?_⟩
    rw [prod_insert hn,Function.update_self]
    have rest : ∏ q ∈ B, (1-t^q)^(Function.update a p c q) = tile S m' t := by
      rw [ha]
      refine prod_congr rfl fun q h => ?_
      rw [Function.update_of_ne (show q ≠ p by rintro rfl; contradiction)]
    rw [rest,← orbit_product hp.pos t ht,← prod_zpow]
    have lay : ∏ x ∈ S, (if x ∈ R then (1-RatFunc.C x*t)^c else 1) =
        ∏ x ∈ R, (1-RatFunc.C x*t)^c := by rw [prod_ite_mem,inter_eq_right.mpr hR]
    rw [← lay]
    unfold tile
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun x _ => ?_
    by_cases h : x ∈ R
    · simp only [h,ite_true,m',← zpow_add₀ (nz x),add_sub_cancel]
    · simp [h,m']


end PrimeOrbits

namespace PrimeOrbits
variable {E : Type} [Field E]

lemma atom (x : E) : (1-RatFunc.C x*(RatFunc.X : RatFunc E)) ≠ 0 := by
  have j : (1-C x*X : Polynomial E) ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simp at this
  simpa using RatFunc.algebraMap_ne_zero j

lemma atomNeg (x : E) : (1-RatFunc.C x*(-(RatFunc.X : RatFunc E))) ≠ 0 := by
  simpa using atom (-x)

lemma tile_add (S : Finset E) (m n : E → ℤ) (t : RatFunc E)
    (h : ∀ z : E, 1-RatFunc.C z*t ≠ 0) :
    tile S (m+n) t = tile S m t*tile S n t := by
  simp only [tile,Pi.add_apply,zpow_add₀ (h _),prod_mul_distrib]

lemma tile_sub (S : Finset E) (m n : E → ℤ) (t : RatFunc E)
    (h : ∀ z : E, 1-RatFunc.C z*t ≠ 0) :
    tile S (m-n) t = tile S m t/tile S n t := by
  simp only [tile,Pi.sub_apply,zpow_sub₀ (h _),prod_div_distrib]

lemma moment_add (S : Finset E) (m n : E → ℤ) (k : ℕ) :
    moment S (m+n) k = moment S m k + moment S n k := by
  simp only [moment,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

lemma moment_sub (S : Finset E) (m n : E → ℤ) (k : ℕ) :
    moment S (m-n) k = moment S m k - moment S n k := by
  simp only [moment,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]

/-- Encoding a polynomial together with the first two logarithmic derivatives
at the origin. The sign of the linear term distinguishes the two orbits. -/
def Rep (S : Finset E) (f : Polynomial E) : Prop :=
  ∃ a b : E → ℤ,
    (algebraMap (Polynomial E) (RatFunc E)) f = RatFunc.C (f.eval 0) * (tile S a (RatFunc.X : RatFunc E) * tile S b (-(RatFunc.X : RatFunc E))) ∧
    (derivative f).eval 0 = f.eval 0 * (moment S b 1 - moment S a 1) ∧
    (derivative (derivative f)).eval 0 = f.eval 0 *
      ((moment S b 1 - moment S a 1)^2 - (moment S b 2 + moment S a 2))

theorem Rep.mul {S : Finset E} {f g : Polynomial E} (hf : Rep S f) (hg : Rep S g) :
    Rep S (f*g) := by
  obtain ⟨a,b,v,d,r⟩ := hf
  obtain ⟨c,e,u,l,w⟩ := hg
  refine ⟨a+c,b+e,?_,?_,?_⟩
  · rw [map_mul,v,u,eval_mul,map_mul,tile_add _ _ _ _ atom,tile_add _ _ _ _ atomNeg]
    ring
  · simp only [derivative_mul,eval_add,eval_mul,d,l,moment_add];ring
  · simp only [derivative_mul,derivative_add,eval_add,eval_mul,r,w,d,l,moment_add];ring

theorem repC (S : Finset E) (c : E) : Rep S (C c) := by
  exact ⟨0,0,by simp [tile],by simp [moment],by simp [moment]⟩

theorem repLin (S : Finset E) (x : E) (hx : x ≠ 0) (h : x⁻¹ ∈ S ∨ -x⁻¹ ∈ S) :
    Rep S (X - C x) := by
  classical
  let g (z y : E) : ℤ := if z=y then 1 else 0
  have gj (z : E) (hz : z ∈ S) (k : ℕ) : moment S (g z) k = z^k := by
    simp [moment,g,ite_mul,hz]
  have gt (z : E) (hz : z ∈ S) (t : RatFunc E) : tile S (g z) t = 1-RatFunc.C z*t := by
    unfold tile
    rw [prod_eq_single_of_mem z hz (fun y _ hy => by simp [g,Ne.symm hy])]
    simp [g]
  have nm : RatFunc.C x ≠ 0 := fun e => hx (RatFunc.C.injective (e.trans (map_zero _).symm))
  rcases h with h|h
  · refine ⟨g x⁻¹,0,?_,?_,?_⟩
    · rw [gt _ h];simp [tile];field_simp;ring
    · rw [gj _ h];simp [moment,hx]
    · rw [gj _ h,gj _ h];simp [moment]
  · refine ⟨0,g (-x⁻¹),?_,?_,?_⟩
    · rw [gt _ h];simp [tile];field_simp;ring
    · rw [gj _ h];simp [moment,hx]
    · rw [gj _ h,gj _ h];simp [moment]

variable [IsAlgClosed E]

theorem represent (S : Finset E) (f : Polynomial E)
    (h : ∀ x : E, f.eval x = 0 → x ≠ 0 ∧ (x⁻¹ ∈ S ∨ -x⁻¹ ∈ S)) : Rep S f := by
  have nf : f ≠ 0 := by
    rintro rfl
    exact (h 0 (by simp)).1 rfl
  suffices r : ∀ s : Multiset E, s ≤ f.roots →
      Rep S (s.map (fun x => X-C x)).prod by
    exact ((IsAlgClosed.splits f).eq_prod_roots).symm ▸
      (repC S f.leadingCoeff).mul (r f.roots le_rfl)
  intro s
  induction s using Multiset.induction_on with
  | empty => simpa using fun _ : (0:Multiset E) ≤ f.roots => repC S 1
  | @cons a s ih =>
    intro hs
    have ha : a ∈ f.roots := Multiset.mem_of_le hs (Multiset.mem_cons_self _ _)
    obtain ⟨u,v⟩ := h a ((mem_roots nf).mp ha)
    rw [Multiset.map_cons,Multiset.prod_cons]
    exact (repLin S a u v).mul (ih ((Multiset.le_cons_self _ _).trans hs))


variable [CharZero E]

lemma classify (S : Finset E) (B : Finset ℕ)
    (hb : ∀ p ∈ B, Nat.Prime p ∧ Odd p)
    (cover : ∀ p ∈ B, nthRootsFinset p (1:E) ⊆ S)
    (hs : ∀ x ∈ S, narrow B x) (f g : Polynomial E)
    (hf : Rep S f) (hg : Rep S g) (g0 : g.eval 0 ≠ 0)
    (e0 : f.eval 0 = g.eval 0)
    (e1 : (derivative f).eval 0 = (derivative g).eval 0)
    (e2 : (derivative (derivative f)).eval 0 = (derivative (derivative g)).eval 0) :
    ∃ a b : ℕ → ℤ, (algebraMap (Polynomial E) (RatFunc E)) f / (algebraMap (Polynomial E) (RatFunc E)) g = ∏ p ∈ B, ((1-(RatFunc.X : RatFunc E)^p)^(a p)*(1+(RatFunc.X : RatFunc E)^p)^(b p)) := by
  obtain ⟨c,d,fc,fd,fr⟩ := hf
  obtain ⟨u,v,gu,gv,gr⟩ := hg
  rw [fd,gv,e0] at e1
  have rel := mul_left_cancel₀ g0 e1
  rw [fr,gr,e0,rel] at e2
  have rel' := mul_left_cancel₀ g0 e2
  have sm : moment S ((d-v)+(c-u)) 2 = 0 := by
    rw [moment_add,moment_sub,moment_sub]
    linear_combination -rel'
  have hb' (p) (hp : p ∈ B) := (hb p hp).1
  have hn : 0 < ∏ q ∈ B,q := prod_pos fun p h => (hb' p h).pos
  have cp : Nat.Coprime 2 (∏ q ∈ B,q) := Nat.coprime_prod_right_iff.mpr fun p h =>
    Nat.coprime_two_left.mpr (hb p h).2
  have h := (transport S ((d-v)+(c-u)) hn (fun x hx _ => annihilate (hs x hx)) cp).mpr sm
  rw [moment_add,moment_sub,moment_sub] at h
  have hm : moment S (c-u) 1 = 0 := by rw [moment_sub];linear_combination (h-rel)/2
  have hn' : moment S (d-v) 1 = 0 := by rw [moment_sub];linear_combination (h+rel)/2
  obtain ⟨a,ha⟩ := decompose S (RatFunc.X : RatFunc E) RatFunc.X_ne_zero atom B hb' cover (c-u)
    (fun x hx _ => hs x hx) hm
  obtain ⟨b,hd⟩ := decompose S (-(RatFunc.X : RatFunc E)) (neg_ne_zero.mpr RatFunc.X_ne_zero) atomNeg B hb' cover
    (d-v) (fun x hx _ => hs x hx) hn'
  refine ⟨a,b,?_⟩
  have hz : RatFunc.C (g.eval 0) ≠ 0 := fun e => g0 (RatFunc.C.injective (e.trans (map_zero _).symm))
  have hb'' : tile S (d-v) (-(RatFunc.X : RatFunc E)) = ∏ p ∈ B, (1+(RatFunc.X : RatFunc E)^p)^(b p) := by
    rw [hd]
    exact prod_congr rfl (fun p hp => by rw [(hb p hp).2.neg_pow,sub_neg_eq_add])
  rw [fc,gu,e0,mul_div_mul_left _ _ hz,prod_mul_distrib,← ha,← hb'',
    tile_sub _ _ _ _ atom,tile_sub _ _ _ _ atomNeg,div_mul_div_comm]


end PrimeOrbits

namespace PrimeOrbits
variable {E K : Type} [Field E] [Field K]

def safe (B : Finset ℕ) (g : Polynomial E) := ∀ x : E, g.eval x = 0 → ∃ p ∈ B, x^(2*p)=1

lemma safe.mul {B : Finset ℕ} {f g : Polynomial E} (a : safe B f) (b : safe B g) :
    safe B (f*g) := by
  intro x h
  rw [eval_mul,mul_eq_zero] at h
  exact h.elim (a x) (b x)

lemma safe.zero {B : Finset ℕ} {g : Polynomial E} (a : safe B g)
    (hb : ∀ p ∈ B, Nat.Prime p ∧ Odd p) : g.eval 0 ≠ 0 := by
  intro e
  obtain ⟨p,hp,h⟩ := a 0 e
  rw [zero_pow (mul_ne_zero (by decide) (hb p hp).1.ne_zero)] at h
  exact zero_ne_one h

def frac (B : Finset ℕ) (u : RatFunc E) :=
  ∃ f g : Polynomial E, safe B g ∧ u*(algebraMap (Polynomial E) (RatFunc E)) g = (algebraMap (Polynomial E) (RatFunc E)) f

def data (B : Finset ℕ) (K : Type) [Field K] :=
  Algebra.adjoin K (({RatFunc.X} : Set (RatFunc K)) ∪
    (fun p : ℕ => (1-RatFunc.X^(2*p))⁻¹) '' (B : Set ℕ))

lemma divisors {B : Finset ℕ} (hb : ∀ p ∈ B, Nat.Prime p ∧ Odd p)
    (φ : RatFunc K →+* RatFunc E) (hφ : φ RatFunc.X = RatFunc.X)
    (hc : ∀ c : K, ∃ a : E, φ (RatFunc.C c) = RatFunc.C a)
    {u : RatFunc K} (hu : u ∈ data B K) : frac B (φ u) := by
  have one : safe B (1:Polynomial E) := fun x hx => by simp at hx
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with h|⟨p,hp,rfl⟩
    · have ex : x = RatFunc.X := h
      exact ⟨X,1,one,by simp [ex,hφ]⟩
    · have h : safe B (1-X^(2*p) : Polynomial E) := by
        intro z hz
        simp only [eval_sub,eval_one,eval_pow,eval_X,sub_eq_zero] at hz
        exact ⟨p,hp,hz.symm⟩
      have n := RatFunc.algebraMap_ne_zero (x:=(1-X^(2*p) : Polynomial E))
        (fun e => h.zero hb (by simp [e]))
      refine ⟨1,1-X^(2*p),h,?_⟩
      rw [map_inv₀,map_sub,map_pow,hφ,map_one,map_one,map_sub,map_one,map_pow,RatFunc.algebraMap_X]
      exact inv_mul_cancel₀ (by simpa using n : 1-(RatFunc.X : RatFunc E)^(2*p) ≠ 0)
  | algebraMap c =>
    obtain ⟨b,eq⟩ := hc c
    exact ⟨C b,1,one,by simpa [RatFunc.algebraMap_eq_C] using eq⟩
  | add x y _ _ r s =>
    obtain ⟨a,b,d,e⟩ := r
    obtain ⟨c,f,h,l⟩ := s
    refine ⟨a*f+c*b,b*f,d.mul h,?_⟩
    rw [map_add,map_mul,map_add,map_mul,map_mul,← e,← l]
    ring
  | mul x y _ _ r s =>
    obtain ⟨a,b,d,e⟩ := r
    obtain ⟨c,f,h,l⟩ := s
    refine ⟨a*c,b*f,d.mul h,?_⟩
    rw [map_mul,map_mul,map_mul,← e,← l]
    ring

lemma jets (f g b d : Polynomial E)
    (hd : d.eval 0 ≠ 0) (e : (f-g)*d = X^3*b) :
    f.eval 0 = g.eval 0 ∧ (derivative f).eval 0 = (derivative g).eval 0 ∧
    (derivative (derivative f)).eval 0 = (derivative (derivative g)).eval 0 := by
  have h := congrArg (eval 0) e
  have v := congrArg (fun a => eval 0 (derivative a)) e
  have w := congrArg (fun a => eval 0 (derivative (derivative a))) e
  simp [hd,sub_eq_zero] at h
  norm_num [derivative_pow,h,hd,sub_eq_zero] at v
  norm_num [derivative_pow,h,v,hd,sub_eq_zero] at w
  exact ⟨h,v,w⟩

variable [IsAlgClosed E] [CharZero E]

lemma forward {B : Finset ℕ} (hb : ∀ p ∈ B, Nat.Prime p ∧ Odd p)
    (u h : RatFunc E) (hu : frac B u) (hi : frac B u⁻¹) (hh : frac B h)
    (nz : u ≠ 0) (e : u-1=RatFunc.X^3*h) :
    ∃ a b : ℕ → ℤ, u = ∏ p ∈ B, ((1-RatFunc.X^p)^(a p)*(1+RatFunc.X^p)^(b p)) := by
  classical
  obtain ⟨f,g,hg,ef⟩ := hu
  obtain ⟨v,w,hw,ev⟩ := hi
  obtain ⟨b,d,hd,eb⟩ := hh
  have hf : safe B f := by
    have z : f*v=g*w := by
      apply RatFunc.algebraMap_injective E
      rw [map_mul,← ef,← ev,mul_mul_mul_comm,mul_inv_cancel₀ nz,one_mul,map_mul]
    intro x hx
    have eq := congrArg (eval x) z
    rw [eval_mul,hx,zero_mul] at eq
    exact (hg.mul hw) x eq.symm
  have j : (f-g)*d = X^3*(b*g) := by
    apply RatFunc.algebraMap_injective E
    rw [map_mul,map_sub,← ef,map_mul,map_pow,RatFunc.algebraMap_X,map_mul,← eb]
    linear_combination ((algebraMap (Polynomial E) (RatFunc E)) g)*((algebraMap (Polynomial E) (RatFunc E)) d)*e
  obtain ⟨e0,e1,e2⟩ := jets f g (b*g) d (hd.zero hb) j
  let S := B.biUnion (fun p => nthRootsFinset p (1:E))
  have cover (p) (hp : p ∈ B) : nthRootsFinset p (1:E) ⊆ S :=
    fun _ hx => mem_biUnion.mpr ⟨p,hp,hx⟩
  have thin (x : E) (hx : x ∈ S) : narrow B x := by
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hx
    exact Or.inr ⟨p,hp,(mem_nthRootsFinset (hb p hp).1.pos _).mp h⟩
  have make (a : Polynomial E) (ha : safe B a) : Rep S a := by
    apply represent
    intro x hx
    obtain ⟨p,hp,ex⟩ := ha x hx
    have pos := (hb p hp).1.pos
    refine ⟨fun e => ha.zero hb (e ▸ hx),?_⟩
    rw [mul_comm,pow_mul,sq_eq_one_iff] at ex
    rcases ex with ex|ex
    · left;apply cover p hp
      rw [mem_nthRootsFinset pos,inv_pow,ex,inv_one]
    · right;apply cover p hp
      rw [mem_nthRootsFinset pos,(hb p hp).2.neg_pow,inv_pow,ex]
      simp
  have eq : u = (algebraMap (Polynomial E) (RatFunc E)) f / (algebraMap (Polynomial E) (RatFunc E)) g := (eq_div_iff (RatFunc.algebraMap_ne_zero
    (fun z => hg.zero hb (by rw [z,eval_zero])))).mpr ef
  rw [eq]
  exact classify S B hb cover thin f g (make _ hf) (make _ hg) (hg.zero hb) e0 e1 e2

end PrimeOrbits

namespace PrimeOrbits
variable {K : Type} [Field K]

def congruent (L : Subalgebra K (RatFunc K)) (u : RatFunc K) :=
  u ∈ L ∧ u⁻¹ ∈ L ∧ u ≠ 0 ∧ ∃ h ∈ L, u-1=(RatFunc.X : RatFunc K)^3*h

variable {L : Subalgebra K (RatFunc K)} {u v : RatFunc K}

lemma congruent.one : congruent L 1 :=
  ⟨L.one_mem,by simp,one_ne_zero,0,L.zero_mem,by simp⟩

lemma congruent.mul (a : congruent L u) (b : congruent L v) : congruent L (u*v) := by
  obtain ⟨x,y,z,p,hp,e⟩ := a
  obtain ⟨l,r,s,q,hq,f⟩ := b
  exact ⟨L.mul_mem x l,by rw [mul_inv]; exact L.mul_mem y r,mul_ne_zero z s,p*v+q,
    L.add_mem (L.mul_mem hp l) hq,by linear_combination v*e+f⟩

lemma congruent.inv (a : congruent L u) : congruent L u⁻¹ := by
  obtain ⟨x,y,z,p,hp,e⟩ := a
  refine ⟨y,by rwa [inv_inv],inv_ne_zero z,-(u⁻¹*p),L.neg_mem (L.mul_mem y hp),?_⟩
  linear_combination -u⁻¹*e + inv_mul_cancel₀ z

lemma congruent.pow (a : congruent L u) (n : ℕ) : congruent L (u^n) := by
  induction n with
  | zero => rw [pow_zero];exact congruent.one
  | succ n ih => rw [pow_succ];exact ih.mul a

lemma congruent.zpow (a : congruent L u) (n : ℤ) : congruent L (u^n) := by
  cases n with
  | ofNat n => simpa using a.pow n
  | negSucc n => simpa using (a.pow (n+1)).inv

lemma congruent.prod {B : Finset ℕ} {f : ℕ → RatFunc K} (a : ∀ p ∈ B, congruent L (f p)) :
    congruent L (∏ p ∈ B, f p) := by
  induction B using Finset.induction_on with
  | empty => rw [prod_empty];exact congruent.one
  | @insert p B h ih =>
    rw [prod_insert h]
    exact (a p (mem_insert_self p _)).mul (ih (fun q e => a q (mem_insert_of_mem e)))

lemma pair {B : Finset ℕ} {p : ℕ} (hp : p ∈ B) (ph : p.Prime ∧ Odd p) :
    congruent (data B K) (1-(RatFunc.X : RatFunc K)^p) ∧ congruent (data B K) (1+(RatFunc.X : RatFunc K)^p) := by
  let A := data B K
  have x : (RatFunc.X : RatFunc K) ∈ A := Algebra.subset_adjoin (Or.inl rfl)
  have y : (1-(RatFunc.X : RatFunc K)^(2*p))⁻¹ ∈ A := Algebra.subset_adjoin (Or.inr ⟨p,hp,rfl⟩)
  have l : 3 ≤ p := by
    have := ph.1.two_le
    obtain ⟨k,hk⟩ := ph.2
    omega
  have e : (1-(RatFunc.X : RatFunc K)^p)*(1+(RatFunc.X : RatFunc K)^p) = 1-(RatFunc.X : RatFunc K)^(2*p) := by rw [mul_comm 2,pow_mul];ring
  have j : 1-(RatFunc.X : RatFunc K)^(2*p) ≠ 0 := by
    intro h
    apply RatFunc.transcendental_X (K:=K) |>.pow (n:=2*p) (by omega)
    rw [← sub_eq_zero.mp h]
    exact isAlgebraic_one
  have hz : (1-(RatFunc.X : RatFunc K)^p)*(1+(RatFunc.X : RatFunc K)^p) ≠ 0 := by rwa [e]
  have u := A.sub_mem A.one_mem (A.pow_mem x p)
  have v := A.add_mem A.one_mem (A.pow_mem x p)
  have q := A.pow_mem x (p-3)
  have r : (RatFunc.X : RatFunc K)^3*(RatFunc.X : RatFunc K)^(p-3)=(RatFunc.X : RatFunc K)^p := by rw [← pow_add,Nat.add_sub_of_le l]
  constructor
  · refine ⟨u,?_,left_ne_zero_of_mul hz,-((RatFunc.X : RatFunc K)^(p-3)),A.neg_mem q,by rw [mul_neg,r];ring⟩
    have w := A.mul_mem v y
    rw [← e,mul_inv,mul_left_comm,mul_inv_cancel₀ (right_ne_zero_of_mul hz),mul_one] at w
    exact w
  · refine ⟨v,?_,right_ne_zero_of_mul hz,(RatFunc.X : RatFunc K)^(p-3),q,by rw [r];ring⟩
    have w := A.mul_mem u y
    rw [← e,mul_inv,← mul_assoc,mul_inv_cancel₀ (left_ne_zero_of_mul hz),one_mul] at w
    exact w

lemma extension (K E : Type) [Field K] [Field E] [Algebra K E] :
    ∃ φ : RatFunc K →+* RatFunc E, φ RatFunc.X = RatFunc.X ∧
      ∀ c : K, ∃ a : E, φ (RatFunc.C c) = RatFunc.C a := by
  let ψ := (algebraMap (Polynomial E) (RatFunc E)).comp (mapRingHom (algebraMap K E))
  have inj : Function.Injective ψ :=
    (RatFunc.algebraMap_injective E).comp (Polynomial.map_injective _ (algebraMap K E).injective)
  have h : nonZeroDivisors (Polynomial K) ≤ (nonZeroDivisors (RatFunc E)).comap ψ := by
    intro x hx
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun e => mem_nonZeroDivisors_iff_ne_zero.mp hx
      (inj (e.trans (map_zero ψ).symm)))
  exact ⟨RatFunc.liftRingHom ψ h,by simp [RatFunc.liftRingHom_X,ψ],
    fun c => ⟨algebraMap K E c,by simp [RatFunc.liftRingHom_C,ψ]⟩⟩

end PrimeOrbits

open PrimeOrbits

theorem Conjectures.CenterManuscripts.PunctureUnitRigidity : (by
  classical
  exact ∀ (K : Type) [Field K] [CharZero K] (B : Finset ℕ), (∀ p ∈ B, Nat.Prime p ∧ Odd p) → let T := (RatFunc.X : RatFunc K); let L := Algebra.adjoin K (({T} : Set (RatFunc K)) ∪ (fun p : ℕ => (1-T^(2*p))⁻¹) '' (B : Set ℕ)); ∀ u : RatFunc K, ((u ∈ L ∧ u⁻¹ ∈ L ∧ u ≠ 0 ∧ (∃ h ∈ L, u-1=T^3*h)) ↔ ∃ a b : (ℕ → ℤ), u = ∏ p ∈ B, (1-T^p)^(a p)*(1+T^p)^(b p))) := by
  intro K _ _ B hb T L u
  constructor
  · rintro ⟨a,b,c,h,d,e⟩
    obtain ⟨φ,hφ,hc⟩ := extension K (AlgebraicClosure K)
    have d' := divisors hb φ hφ hc d
    have b' := divisors hb φ hφ hc b
    rw [map_inv₀] at b'
    have j := congrArg φ e
    dsimp [T] at j
    rw [map_sub,map_one,map_mul,map_pow,hφ] at j
    obtain ⟨m,n,f⟩ := forward hb _ _ (divisors hb φ hφ hc a) b' d' (fun e => c (φ.injective (e.trans (map_zero _).symm))) j
    refine ⟨m,n,φ.injective ?_⟩
    simpa only [T,map_prod,map_mul,map_zpow₀,map_sub,map_one,map_pow,map_add,hφ] using f
  rintro ⟨a,b,rfl⟩
  exact congruent.prod (L:=data B K) (fun p hp => ((pair hp (hb p hp)).1.zpow (a p)).mul
    ((pair hp (hb p hp)).2.zpow (b p)))
