import Conjectures.TriangleLogSaving.Dc06.Track
import Conjectures.TriangleLogSaving.Dc06.Ports
import Conjectures.TriangleLogSaving.Dc06.Split

-- Adapted from our earlier DB12 Combine, DC07 Exchange and DA09 Product and Exchange.
open Finset
open scoped Classical
noncomputable section
namespace Spill

open Lanes Wdg
variable {m b r C J K Z N D : ℕ} {X V d δ u : ℝ}
variable {M : ℕ → ℕ → ℕ} {L R : ℕ → ℕ × ℕ} {x y : ℕ → ℕ}

private theorem edgeLayer {c i p q : ℕ} {s t : ℕ × ℕ}
    (he : (p,q) ∈ road m K Z N s t c i V d δ) :
    ∃ j < K/m^2, p ∈ level m K Z s t (lane m K c j) i V d δ ∧
      q ∈ level m K Z s t (lane m K c j) (i+1) V d δ ∧ (N-p*q).Prime := by
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp he).1
  exact ⟨j,mem_range.mp hj,ha,hb,(mem_filter.mp he).2⟩

private theorem factorEq {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : a.Prime)
    (hd : a ∣ p*q) : a = p ∨ a = q :=
  (ha.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq ha hp).mp
    (Nat.prime_dvd_prime_iff_eq ha hq).mp

private theorem edgeEnds (g : Env m K Z N D X V d δ u) {s t : ℕ × ℕ} {l i p : ℕ}
    (hp : p ∈ level m K Z s t l i V d δ) :
    (i = 0 → p ∈ band Z (B m δ) (Q m s d δ 0)) ∧
    (i = 1 → p ∈ band Z (A m δ) (P m s V δ)) ∧
    (i = 2*K → p ∈ band Z (A m δ) (P m t V δ)) ∧
    (i = 2*K+1 → p ∈ band Z (B m δ) (Q m t d δ (1/2))) := by
  have hk := g.k
  refine ⟨?_,?_,?_,?_⟩ <;> intro he <;> subst i <;>
    simpa (disch := omega) [level, width, mark, show K ≠ 0 by omega] using hp

private theorem midEdge (g : Env m K Z N D X V d δ u) (f : Plan b r m C J M L R x y)
    {c i j p : ℕ} (hc : c<C) (hj : j < K/m^2) (hi : 1 ≤ i) (hi' : i ≤ 2*K)
    (hp : p ∈ level m K Z (L c) (R c) (lane m K c j) i V d δ) :
    ((i = 1 ∨ i = 2*K) ∧ (p:ℝ) < V) ∨
    (2 ≤ i ∧ i < 2*K ∧ V < (p:ℝ) ∧ p ∈ layer K Z V δ (lane m K c j) i) := by
  by_cases h : i = 1 ∨ i = 2*K
  · refine Or.inl ⟨h,?_⟩
    rcases h with h | h
    · exact lt_of_lt_of_le (mem_filter.mp ((edgeEnds g hp).2.1 h)).2.2.2
        (ports g (f.first c hc).2 0 (.inl rfl)).2.2.2.2.1
    · exact lt_of_lt_of_le (mem_filter.mp ((edgeEnds g hp).2.2.1 h)).2.2.2
        (ports g (f.last c hc).2 0 (.inl rfl)).2.2.2.2.1
  have ha : p ∈ layer K Z V δ (lane m K c j) i := by
    simpa only [level,width,mark,layer,wide, ite_eq_right (show ¬(i = 0 ∨ i = 2*K+1) by omega),
      ite_eq_right h,ite_eq_right (show i ≠ 0 by omega),ite_eq_right (show i ≠ 2*K+1 by omega),
      ite_eq_right (show i ≠ 1 by omega),ite_eq_right (show i ≠ 2*K by omega),
      ite_eq_right (show ¬(i ≤ 1 ∨ 2*K ≤ i) by omega)] using hp
  have hl := safeLane g (c := c) (by have := f.upper; omega) hj
  exact Or.inr ⟨by omega,by omega,(inRange g.toSite hl (by omega) (by omega) ha).1,ha⟩

private theorem edgeEq (g : Env m K Z N D X V d δ u) (f : Plan b r m C J M L R x y)
    (gr : ∀ c<C, Route m K Z N D X V d δ u (L c) (R c))
    {c i j p c' i' j' p' : ℕ}
    (hc : c<C) (hj : j < K/m^2) (hi : i ≤ 2*K+1)
    (hp : p ∈ level m K Z (L c) (R c) (lane m K c j) i V d δ)
    (hc' : c'<C) (hj' : j' < K/m^2) (hi' : i' ≤ 2*K+1)
    (hp' : p' ∈ level m K Z (L c') (R c') (lane m K c' j') i' V d δ) (he : p = p') :
    (i = i' ∧ c = c') ∨ ((i = 1 ∨ i = 2*K) ∧ (i' = 1 ∨ i' = 2*K)) ∨
      (i = i' ∧ (i = 0 ∨ i = 2*K+1)) := by
  subst p'
  have hC := f.upper
  have hl := safeLane g (c := c) (by omega) hj
  have hl' := safeLane g (c := c') (by omega) hj'
  have h := (gr c hc).edge _ hl i hi p hp
  have h' := (gr c' hc').edge _ hl' i' hi' p hp'
  by_cases hd : D < p
  · right; right
    refine ⟨?_,h.mp hd⟩
    rcases h.mp hd with a|a <;> rcases h'.mp hd with b'|b'
    · omega
    · have := (sepQ g (f.first _ hc).2 (f.last _ hc').2 (.inl rfl) (.inr rfl)
        ((edgeEnds g hp).1 a) ((edgeEnds g hp').2.2.2 b')).2
      norm_num at this
    · have := (sepQ g (f.last _ hc).2 (f.first _ hc').2 (.inr rfl) (.inl rfl)
        ((edgeEnds g hp).2.2.2 a) ((edgeEnds g hp').1 b')).2
      norm_num at this
    · omega
  rcases midEdge g f hc hj (by omega) (by omega) hp with ⟨a,pa⟩|⟨a,b1,pa,ua⟩ <;>
    rcases midEdge g f hc' hj' (by omega) (by omega) hp' with ⟨a',pa'⟩|⟨a',b2,pa',ub⟩
  · exact .inr (.inl ⟨a,a'⟩)
  · exact (lt_asymm pa pa').elim
  · exact (lt_asymm pa pa').elim
  · obtain ⟨hi0,hj0⟩ := Lanes.inner g.toSite hl a b1 hl' a' b2 ua ub
    have hh := congrArg (fun z => z / (K/m^2)) hj0
    simp only [lane, Nat.add_comm (c * _) j, Nat.add_comm (c' * _) j', Nat.add_mul_div_right _ _ (by omega : 0 < K/m^2), Nat.div_eq_of_lt hj,
      Nat.div_eq_of_lt hj', zero_add] at hh
    exact .inl ⟨hi0,hh⟩

theorem material (g : Env m K Z N D X V d δ u) (f : Plan b r m C J M L R x y)
    (gr : ∀ c<C, Route m K Z N D X V d δ u (L c) (R c)) {c i p q : ℕ}
    (hc : c<C) (hi : i ≤ 2*K) (h : (p,q) ∈ road m K Z N (L c) (R c) c i V d δ) :
    p.Prime ∧ q.Prime ∧ p*q ∈ fine N ∧ (D<p ↔ i=0) ∧ (D<q ↔ i=2*K) ∧
    (i=0 → bin b V δ q = x c) ∧ (i=2*K → bin b V δ p = y c) := by
  have hk := g.k
  obtain ⟨j,hj,ha,hb,hpr⟩ := edgeLayer h
  let l := lane m K c j
  have hlane : l < K := safeLane g (by have := f.upper; omega) hj
  have env := g
  have g := gr c hc
  obtain ⟨hp,pl,pu⟩ := (mem_filter.mp ha).2
  obtain ⟨hq,ql,qu⟩ := (mem_filter.mp hb).2
  obtain ⟨hl,hu⟩ := g.prodOK l hlane i hi
  have half := g.half
  obtain ⟨⟨⟨pa,_,_⟩,_,_⟩,pc⟩ := g.size l hlane i (by omega)
  obtain ⟨⟨⟨qa,_,_⟩,_,_⟩,qc⟩ := g.size l hlane (i+1) (by omega)
  have h1 : N ≤ 4*(p*q) := by
    have H := mul_le_mul pl ql (by linarith) (by positivity)
    exact_mod_cast (show (N:ℝ) ≤ 4*(p*(q:ℝ)) by linarith)
  have h2 : 2*(p*q) < N := by
    have H : (p:ℝ) * q < ((1+width m K i δ)*mark m K (L c) (R c) l i V d δ)*((1+width m K (i+1) δ)*mark m K (L c) (R c) l (i+1) V d δ) := by
      have hpos : 0 < (q:ℝ) := by exact_mod_cast hq.pos
      have hpos' : 0 < (1+width m K i δ)*mark m K (L c) (R c) l i V d δ := by linarith
      gcongr
    exact_mod_cast (show 2*(p*(q:ℝ)) < N by linarith)
  have hpq := Nat.mul_pos hp.pos hq.pos
  have hne : p*q ≠ 1 := by
    have := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  refine ⟨hp,hq,?_,?_,?_,?_,?_⟩
  · simp only [fine, mem_filter, mem_Icc]
    refine ⟨⟨⟨⟨by omega,by omega⟩,h1,h2⟩,hpr,?_⟩,?_⟩
    · rcases factorEq hp hq (Nat.minFac_prime hne) (Nat.minFac_dvd _) with hm|hm
      · rw [hm]
        exact_mod_cast pc.trans_le (pow_le_pow_left₀ (by linarith) pl 3)
      · rw [hm]
        exact_mod_cast qc.trans_le (pow_le_pow_left₀ (by linarith) ql 3)
    · rintro ⟨a,hh⟩
      obtain ⟨b,hb'⟩ := hp.dvd_of_dvd_pow (show p ∣ a^2 by rw [hh]; exact dvd_mul_right _ _)
      have eq : q = p*b^2 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← hh,hb']; ring)
      have := edgeEq env f gr hc hj (by omega) ha hc hj (by omega) hb
        ((Nat.prime_dvd_prime_iff_eq hp hq).mp ⟨_,eq⟩)
      omega
  · rw [g.edge l hlane i (by omega) p ha]
    omega
  · rw [g.edge l hlane (i+1) (by omega) q hb]
    omega
  · intro he
    exact bin_ok env (f.first c hc).2 ((edgeEnds env hb).2.1 (by omega))
  · intro he
    exact bin_ok env (f.last c hc).2 ((edgeEnds env ha).2.2.1 he)

theorem uniq (g : Env m K Z N D X V d δ u) (f : Plan b r m C J M L R x y)
    (gr : ∀ c<C, Route m K Z N D X V d δ u (L c) (R c)) {c i p q c' i' p' q' : ℕ}
    (hc : c<C) (hi : i ≤ 2*K) (h : (p,q) ∈ road m K Z N (L c) (R c) c i V d δ)
    (hc' : c'<C) (hi' : i' ≤ 2*K) (h' : (p',q') ∈ road m K Z N (L c') (R c') c' i' V d δ)
    (he : p*q=p'*q') : c=c' ∧ i=i' ∧ p=p' ∧ q=q' := by
  have hk := g.k
  obtain ⟨j,hj,ha,hb,_⟩ := edgeLayer h
  obtain ⟨j',hj',ha',hb',_⟩ := edgeLayer h'
  have hp := (mem_filter.mp ha).2.1
  rcases factorEq (mem_filter.mp ha').2.1 (mem_filter.mp hb').2.1 hp
      (by rw [← he]; exact dvd_mul_right _ _) with e|e
  · have eq : q = q' := Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [← e] at he)
    subst p' q'
    have a := edgeEq g f gr hc hj (by omega) ha hc' hj' (by omega) ha' rfl
    have b' := edgeEq g f gr hc hj (by omega) hb hc' hj' (by omega) hb' rfl
    have ei : i = i' := by omega
    refine ⟨?_,ei,rfl,rfl⟩
    by_cases h0 : i = 0
    · apply f.il c hc c' hc'
      have l := (f.first c hc).2
      have l' := (f.first c' hc').2
      exact Prod.ext (sepP g l l' ((edgeEnds g hb).2.1 (by omega)) ((edgeEnds g hb').2.1 (by omega)))
        (sepQ g l l' (.inl rfl) (.inl rfl) ((edgeEnds g ha).1 h0) ((edgeEnds g ha').1 (by omega))).1
    by_cases he' : i = 2*K
    · apply f.ir c hc c' hc'
      have l := (f.last c hc).2
      have l' := (f.last c' hc').2
      exact Prod.ext (sepP g l l' ((edgeEnds g ha).2.2.1 he') ((edgeEnds g ha').2.2.1 (by omega)))
        (sepQ g l l' (.inr rfl) (.inr rfl) ((edgeEnds g hb).2.2.2 (by omega))
          ((edgeEnds g hb').2.2.2 (by omega))).1
    omega
  · have eq : q = p' := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [he,e,mul_comm])
    have a := edgeEq g f gr hc hj (by omega) ha hc' hj' (by omega) hb' e
    have b' := edgeEq g f gr hc hj (by omega) hb hc' hj' (by omega) ha' eq
    omega

end Spill
