import Mathlib
import Conjectures.Collatz.CensusMarkedTime

open Finset LingzeTime LingzeDelay
namespace LingzeFilter

/- Carry the residue modulo c times the power of three at the current level.
   Recombine the classes using uniqueness of the top Newton coefficient. -/

structure Cycle (c k Q : ℕ) : Prop where
  odd : c % 2 = 1
  pos : 0 < Q
  period : 2^Q ≡ 1 [MOD c*3^k]
  least : ∀ i, 0 < i → i < Q → ¬ 2^i ≡ 1 [MOD c*3^k]

variable {c k Q : ℕ}

lemma Cycle.low (cy : Cycle c k Q) {l : ℕ} (h : l ≤ k) :
    2^Q ≡ 1 [MOD c*3^l] :=
  cy.period.of_dvd (Nat.mul_dvd_mul_left c (pow_dvd_pow 3 h))

lemma Cycle.cp (cy : Cycle c k Q) (l r : ℕ) :
    Nat.Coprime (c*3^l) (2^r) := by
  have u : c.Coprime 2 := by
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr cy.odd
  exact (u.mul_left ((by decide : Nat.Coprime 3 2).pow_left l)).pow_right r

/-- The residue of the new starting point after the first odd input. -/
def afterOdd (c l C i : ℕ) :=
  (((c*3^(l+1)+1)/2)^(i+1)*(2^i+3*C)) % (c*3^(l+1))

lemma next_lt (cy : Cycle c k Q) (l C i : ℕ) : afterOdd c l C i < c*3^(l+1) := by
  have pos : 0 < c := by have := cy.odd;omega
  exact Nat.mod_lt _ (by positivity)

lemma next_spec (cy : Cycle c k Q) (l C i : ℕ) :
    2^i+3*C ≡ 2^(i+1)*afterOdd c l C i [MOD c*3^(l+1)] := by
  have odd : (c*3^(l+1)) % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp (by
    simpa using cy.cp (l+1) 1))
  let u := (c*3^(l+1)+1)/2
  have inv : 2*u ≡ 1 [MOD c*3^(l+1)] := by
    rw [show 2*u = 1+c*3^(l+1) by unfold u;omega]
    exact Nat.add_mod_right _ _
  have a := (inv.pow (i+1)).mul_right (2^i+3*C)
  rw [one_pow,one_mul,mul_pow,mul_assoc] at a
  exact a.symm.trans (Nat.ModEq.mul_left _ (Nat.mod_mod _ _).symm)

lemma tiling (cy : Cycle c k Q) (l C r : ℕ) (lt : l < k) :
    afterOdd c l C (Q+r) = afterOdd c l C r := by
  have t := cy.low (show l+1 ≤ k from lt)
  have a := next_spec cy l C (Q+r)
  have b := next_spec cy l C r
  rw [add_assoc,pow_add 2 Q (r+1),mul_assoc,pow_add 2 Q r] at a
  have e := ((t.mul_right (2^r)).add_right (3*C)).symm.trans (a.trans (t.mul_right _))
  rw [one_mul,one_mul] at e
  have z := Nat.ModEq.cancel_left_of_coprime (cy.cp _ _) (e.symm.trans b)
  unfold Nat.ModEq at z
  rwa [Nat.mod_eq_of_lt (next_lt cy _ _ _),Nat.mod_eq_of_lt (next_lt cy _ _ _)] at z

lemma cancelThree (c l x y : ℕ) :
    3*x ≡ 3*y [MOD c*3^(l+1)] ↔ x ≡ y [MOD c*3^l] := by
  rw [pow_succ,← mul_assoc,mul_comm (c*3^l)]
  unfold Nat.ModEq
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  exact ⟨Nat.mul_left_cancel (by decide),congrArg (3*·)⟩

lemma transStep (cy : Cycle c k Q) (l C i x v : ℕ) (h : 3*x+2^i=2^(i+1)*v) :
    x ≡ C [MOD c*3^l] ↔ v ≡ afterOdd c l C i [MOD c*3^(l+1)] := by
  have a := next_spec cy l C i
  rw [add_comm (2^i) (3*C)] at a
  rw [← cancelThree]
  constructor
  · intro e
    apply Nat.ModEq.cancel_left_of_coprime (cy.cp (l+1) (i+1))
    rw [← h]
    exact (e.add_right _).trans a
  · intro e
    have f := (e.mul_left (2^(i+1))).trans a.symm
    rw [← h] at f
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) f

def A (c l B C m y : ℕ) :=
  ∑ z ∈ P l B m y, if B+3^l*z ≡ C [MOD c*3^l] then 1 else 0

lemma splitA (cy : Cycle c k Q) (l B C m y : ℕ) (hb : B < 3^l) (lt : l < k) (g : Good k y) :
    A c l B C m y = ∑ i ∈ range m,
      A c (l+1) (R l B i) (afterOdd c l C i) (remn m i) y := by
  unfold A
  apply sumFirst l B m k y hb lt g _ (fun i z =>
    if R l B i+3^(l+1)*z ≡ afterOdd c l C i [MOD c*3^(l+1)] then 1 else 0)
  intro z i u _ _ e
  simp only [transStep cy l C i _ _ e]

lemma stepA (cy : Cycle c k Q) (l B C m y : ℕ) (hb : B < 3^l) (lt : l < k) (g : Good k y) :
    A c l B C (m+Q) y = A c l B C m y + ∑ i ∈ range Q,
      A c (l+1) (R l B i) (afterOdd c l C i) (remn (m+Q) i) y := by
  have per : 2^Q ≡ 1 [MOD 3^(l+1)] :=
    (cy.low (show l+1 ≤ k from lt)).of_dvd (dvd_mul_left _ _)
  rw [splitA cy l B _ _ _ hb lt g,add_comm m Q,sum_range_add,add_comm (∑ i ∈ range Q, _),
      splitA cy l B _ m _ hb lt g]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  rw [rpc l B i Q per,tiling cy l C i lt,show remn (Q+m) (Q+i)=remn m i by unfold remn; omega]

lemma top (c k B C m y : ℕ) (hb : B < 3^k) (g : Good k y) :
    A c k B C m y = if 2^m*y ≡ C [MOD c*3^k] then N k B m y else 0 := by
  have hx (z : ℕ) (hz : z ∈ P k B m y) : B+3^k*z=2^m*y := by
    have h := actual _ _ _ _ _ _ hb g hz
    have e := ifNo m (B+3^k*z) (by omega)
    rwa [(mem_filter.mp hz).2] at e
  unfold A N
  rw [sum_congr (s₁:=P k B m y) (s₂:=P k B m y) rfl (g:=fun _ =>
      if 2^m*y ≡ C [MOD c*3^k] then 1 else 0) (by
        intro z hz;rw [hx z hz])]
  split <;> simp

lemma top_shift (cy : Cycle c k Q) (B C m t y : ℕ) (hb : B < 3^k) (g : Good k y) :
    A c k B C (m+t*Q) y = A c k B C m y := by
  have f : 2^(m+t*Q)*y ≡ 2^m*y [MOD c*3^k] := by
    rw [mul_comm t Q,pow_add 2 m,pow_mul]
    simpa using ((cy.period.pow t).mul_left (2^m)).mul_right y
  have a : 2^(m+t*Q)*y ≡ C [MOD c*3^k] ↔ 2^m*y ≡ C [MOD c*3^k] :=
    ⟨fun u => f.symm.trans u,fun u => f.trans u⟩
  have t3 := f.of_dvd (dvd_mul_left (3^k) c)
  have b : B ≡ 2^(m+t*Q)*y [MOD 3^k] ↔ B ≡ 2^m*y [MOD 3^k] :=
    ⟨fun u => u.trans t3,fun u => u.trans t3.symm⟩
  simp only [top _ _ _ _ _ _ hb g,noN _ _ _ _ hb g,a,b]

lemma injectTime (cy : Cycle c k Q) (i j : ℕ) (hi : i < Q) (hj : j < Q)
    (h : 2^i ≡ 2^j [MOD c*3^k]) : i = j := by
  have aux (a b : ℕ) (hb : b<Q) (lt : a<b) (t : 2^b ≡ 2^a [MOD c*3^k]) : False := by
    apply cy.least (b-a) (by omega) (by omega)
    apply Nat.ModEq.cancel_left_of_coprime (cy.cp k a)
    rw [← pow_add,Nat.add_sub_of_le lt.le,mul_one]
    exact t
  exact le_antisymm (le_of_not_gt (fun lt => aux _ _ hi lt h)) (le_of_not_gt (fun lt => aux _ _ hj lt h.symm))

lemma solo (l B C y s : ℕ) (cy : Cycle c (l+1) Q) (bl : B<3^l) (g : Good (l+1) y) :
    ∃ a ≤ 1, Rep 1 a (fun t => A c l B C (s+t*Q) y) := by
  let T (i : ℕ) := A c (l+1) (R l B i) (afterOdd c l C i) (remn (s+Q) i) y
  have hit' (i : ℕ) (hi : i<Q) (u : T i ≠ 0) :
      2^i+3*C ≡ 2^(s+Q)*y [MOD c*3^(l+1)] := by
    unfold T at u
    rw [top _ _ _ _ _ _ (rlt _ _ _) g] at u
    split at u
    next h =>
      have e := (next_spec cy l C i).trans (h.symm.mul_left (2^(i+1)))
      rw [← mul_assoc,← pow_add,show i+1+remn (s+Q) i=s+Q by unfold remn;omega] at e
      exact e
    next => contradiction
  refine ⟨∑ i ∈ range Q,T i,?_,?_⟩
  · by_cases e : ∃ i<Q, T i≠0
    · obtain ⟨i,hi,ti⟩ := e
      rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
      · unfold T
        rw [top _ _ _ _ _ _ (rlt _ _ _) g,noN _ _ _ _ (rlt _ _ _) g]
        split_ifs <;> omega
      · intro j hj ji
        by_contra tj
        apply ji
        exact injectTime cy j i (mem_range.mp hj) hi (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (3*C))
          ((hit' j (mem_range.mp hj) tj).trans (hit' i hi ti).symm))
    · push Not at e
      rw [sum_eq_zero (fun i hi => e i (mem_range.mp hi))]
      omega
  · apply rstep (rconst _)
    intro t
    rw [Nat.succ_mul,← add_assoc,stepA cy _ _ _ _ _ bl (by omega) g]
    congr 1
    refine sum_congr rfl ?_
    intro i hi
    have lt := mem_range.mp hi
    rw [show remn (s+t*Q+Q) i=remn (s+Q) i+t*Q by unfold remn;omega]
    exact top_shift cy _ _ _ _ _ (rlt _ _ _) g

lemma rsumV {d : ℕ} {a : ℕ → ℕ} {f : ℕ → ℕ → ℕ} (u : ∀ i<Q, Rep d (a i) (f i)) :
    Rep d (∑ i ∈ range Q, a i) (fun t => ∑ i ∈ range Q, f i t) := by
  induction Q with
  | zero => exact ⟨fun _ => 0,by simp,by simp⟩
  | succ Q ih =>
    simp only [sum_range_succ]
    exact radd (ih fun i h => u i (by omega)) (u Q (by omega))

theorem affected (cy : Cycle c k Q) (y d : ℕ) (g : Good k y) :
    ∀ l B C s, B < 3^l → k=l+1+d →
      ∃ a ≤ Q^d, Rep (d+1) a (fun t => A c l B C (s+t*Q) y) := by
  induction d with
  | zero =>
    intro l B C s bl e
    subst k
    rw [pow_zero]
    exact solo l B C y s cy bl g
  | succ d ih =>
    intro l B C s bl e
    let F (i t : ℕ) := A c (l+1) (R l B i) (afterOdd c l C i) (remn (s+Q) i+t*Q) y
    have aux (i : ℕ) : ∃ b ≤ Q^d, Rep (d+1) b (F i) :=
      ih _ _ _ _ (rlt _ _ _) (by omega)
    choose a ha U using aux
    refine ⟨∑ i ∈ range Q,a i,?_,?_⟩
    · exact (sum_le_sum (s:=range Q) (fun i _ => ha i)).trans
        (by rw [sum_const,card_range,smul_eq_mul,pow_succ'])
    · apply rstep (rsumV (Q:=Q) (f:=F) (a:=a) fun i _ => U i)
      intro t
      rw [Nat.succ_mul,← add_assoc,stepA cy _ _ _ _ _ bl (by omega) g]
      congr 1
      refine sum_congr rfl ?_
      intro i hi
      have lt := mem_range.mp hi
      rw [show remn (s+t*Q+Q) i=remn (s+Q) i+t*Q by unfold remn;omega]

lemma diff {d a : ℕ} {f : ℕ → ℕ} (h : Rep (d+1) a f) :
    ∃ g, Rep d a g ∧ ∀ t, f (t+1)=f t+g t := by
  obtain ⟨p,hp,e⟩ := h
  refine ⟨fun t => ∑ i ∈ range (d+1), p (i+1)*t.choose i,
    ⟨fun i => p (i+1),hp,fun _ => rfl⟩,fun t => ?_⟩
  rw [e,e t,sum_range_succ',sum_range_succ' _ (d+1)]
  simp only [Nat.choose_succ_succ,mul_add,sum_add_distrib,Nat.choose_zero_right,Nat.succ_eq_add_one]
  ac_rfl

lemma equal_lead {d a b : ℕ} {f g : ℕ → ℕ} (h : Rep d a f) (k : Rep d b g)
    (e : ∀ i, f i=g i) : a=b := by
  induction d generalizing f g with
  | zero =>
    obtain ⟨p,hp,fp⟩ := h
    obtain ⟨q,hq,gq⟩ := k
    simpa [fp,gq,hp,hq] using e 0
  | succ d ih =>
    obtain ⟨u,hu,eu⟩ := diff h
    obtain ⟨v,hv,ev⟩ := diff k
    apply ih hu hv
    intro t
    have q := e (t+1)
    rw [eu,ev,e t] at q
    exact Nat.add_left_cancel q

lemma repStride {d a : ℕ} {f : ℕ → ℕ} (h : Rep d a f) (j b : ℕ) :
    Rep d (j^d*a) (fun t => f (b+t*j)) := by
  induction d generalizing f b with
  | zero =>
    obtain ⟨p,hp,e⟩ := h
    simp only [e,pow_zero,one_mul,zero_add,sum_range_one,Nat.choose_zero_right,mul_one,hp]
    exact rconst _
  | succ d ih =>
    obtain ⟨g,hg,e⟩ := diff h
    let F (i t : ℕ) := g (b+i+t*j)
    rw [pow_succ',mul_assoc]
    apply rstep (rsum (Q:=j) (f:=F) fun i _ => ih hg (b+i))
    intro t
    have telesc (r : ℕ) : f (b+t*j+r) = f (b+t*j)+∑ i ∈ range r, F i t := by
      induction r with
      | zero => simp
      | succ r hr =>
        rw [← add_assoc,e,hr,sum_range_succ,← add_assoc]
        unfold F
        rw [show b+t*j+r=b+r+t*j by omega]
    rw [Nat.succ_mul,← add_assoc,telesc]

def row (h b m y : ℕ) :=
  (I (h+m)).filter (fun x => x % 2^h=b ∧ U (h+m) x=y)
def bucket (h b m y c r : ℕ) := ((row h b m y).filter fun x => x % c = r).card

lemma reGroup (cy : Cycle c k Q) (h b l m y r w : ℕ) (hb : b < 2^h) (e : K h b=l)
    (hw : (b+2^h*w) % c=r) :
    bucket h b m y c r = A c l (U h b) (U h b+3^l*w) m y := by
  symm
  unfold A bucket row
  rw [card_filter]
  apply Finset.sum_bij (fun z _ => b+2^h*z)
  · intro z hz
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_,?_⟩,?_,?_⟩
    · rw [pow_add]
      exact (Nat.mul_le_mul_left _ lo).trans (Nat.le_add_left _ _)
    · rw [add_assoc,pow_add]
      have le := Nat.mul_le_mul_left (2^h) (Nat.succ_le_of_lt up)
      rw [Nat.mul_succ] at le
      omega
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
    · rw [LingzeDelay.join,shift,e,he]
  · intro z _ w _ eq
    exact Nat.mul_left_cancel (by positivity) (Nat.add_left_cancel eq)
  · intro x hx
    obtain ⟨hin,hm,he⟩ := Finset.mem_filter.mp hx
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hin
    let z := x / 2^h
    have eq : b+2^h*z=x := by rw [← hm];exact Nat.mod_add_div _ _
    rw [pow_add] at lo
    rw [add_assoc,pow_add] at up
    refine ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_,?_⟩,?_⟩,eq⟩
    · by_contra! lt
      have le := Nat.mul_le_mul_left (2^h) (Nat.succ_le_of_lt lt)
      rw [Nat.mul_succ] at le
      omega
    · by_contra! lt
      have le := Nat.mul_le_mul_left (2^h) lt
      omega
    · rw [← eq,LingzeDelay.join,shift,e] at he
      exact he
  · intro z _
    have eq : U h b + 3^l*z ≡ U h b + 3^l*w [MOD c*3^l] ↔
        (b+2^h*z) % c = r := by
      rw [← hw]
      change _ ↔ b+2^h*z ≡ b+2^h*w [MOD c]
      rw [mul_comm c]
      have cp : Nat.Coprime c (2^h) := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr cy.odd)).pow_right _
      constructor
      · intro t
        have u : z ≡ w [MOD c] := Nat.ModEq.mul_left_cancel' (by positivity : 3^l≠0)
          (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) t)
        exact (u.mul_left _).add_left _
      · intro t
        have u : z ≡ w [MOD c] := Nat.ModEq.cancel_left_of_coprime cp
          (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) t)
        exact (u.mul_left' _).add_left _
    simp only [eq]

lemma tag (cy : Cycle c k Q) (h b r : ℕ) (hb : b<2^h) (hr : r<c) :
    ∃ w, (b+2^h*w) % c = r := by
  have cp : Nat.Coprime c (2^h) := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr cy.odd)).pow_right _
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder cp r b
  unfold Nat.ModEq at hz hz'
  rw [Nat.mod_eq_of_lt hb] at hz'
  rw [Nat.mod_eq_of_lt hr] at hz
  refine ⟨z/2^h,?_⟩
  rw [← hz',Nat.mod_add_div,hz]

lemma total (cy : Cycle c k Q) (h b m y : ℕ) (hb : b<2^h) :
    ∑ r ∈ range c, bucket h b m y c r = N (K h b) (U h b) m y := by
  have pos : 0<c := by have := cy.odd;omega
  have h : Set.MapsTo (fun x => x % c) ↑(row h b m y) ↑(range c) :=
    fun x _ => mem_range.mpr (Nat.mod_lt x pos)
  exact (card_eq_sum_card_fiberwise h).symm.trans (reindex _ _ _ _ _ hb rfl)

lemma mass (cy : Cycle c k Q) (h b y s d : ℕ) (hb : b < 2^h)
    (hd : k=K h b+1+d) (g : Good k y) (a : ℕ → ℕ)
    (shape : ∀ r<c, Rep (d+1) (a r) (fun t => bucket h b (s+t*Q) y c r)) :
    period k * (∑ i ∈ range c, a i) = Q^(d+1) := by
  let q := period k
  let F (r t : ℕ) := bucket h b (s+t*Q) y c r
  have bound : U h b < 3^K h b := by simpa using (block h b 1).2 (by simpa using hb)
  have S := rsumV (Q:=c) (a:=a) (f:=F) shape
  have V := (allRows _ _ _ g _ _ s bound hd).1
  have H := equal_lead (repStride S q 0) (repStride V Q 0) (by
    intro t
    simp only [zero_add,F]
    rw [total cy h b _ _ hb]
    rw [mul_assoc,mul_comm q Q,← mul_assoc])
  have pos : 0 < q := by unfold q period; positivity
  apply Nat.mul_left_cancel (show 0 < q^d by positivity)
  rw [← mul_assoc,show q^d*period k=q^(d+1) by rw [pow_succ],H]
  exact mul_comm _ _

lemma powerLower (cy : Cycle c k Q) (hk : 0<k) (hc : ∃ v,c=3^v) :
    period k*c ≤ Q := by
  obtain ⟨v,rfl⟩ := hc
  have e : v+k=v+(k-1)+1 := by omega
  have z := cy.period
  rw [← pow_add,e] at z
  rw [period,mul_assoc,mul_comm (3^(k-1)),← pow_add]
  by_contra! lt
  have key := LingzeDelay.unique (v+(k-1)) Q 0 lt (by positivity) (by rw [pow_zero];exact z)
  exact cy.pos.ne' key

lemma saturated (cy : Cycle c k Q) (hk : 0<k) (d : ℕ) (a : ℕ → ℕ)
    (sumA : period k * (∑ i ∈ range c,a i) = Q^(d+1))
    (bnd : ∀ r<c, a r ≤ Q^d) (hc : ∃ v,c=3^v) :
    ∀ r<c, a r = Q^d := by
  have pin (i : ℕ) (hi : i ∈ range c) : a i ≤ Q^d := bnd i (mem_range.mp hi)
  have eq : ∑ i ∈ range c,a i = ∑ _i ∈ range c,Q^d := by
    refine le_antisymm (sum_le_sum pin) ?_
    apply Nat.le_of_mul_le_mul_left _ (show 0 < period k by unfold period;positivity)
    rw [sumA,sum_const,card_range,smul_eq_mul,← mul_assoc,pow_succ']
    exact Nat.mul_le_mul_right _ (powerLower cy hk hc)
  exact fun r hr => (sum_eq_sum_iff_of_le pin).mp eq r (mem_range.mpr hr)

lemma finish (cy : Cycle c k Q) (h b y s d : ℕ) (hb : b < 2^h)
    (hd : k=K h b+1+d) (g : Good k y) :
    ∃ a : ℕ → ℕ → ℕ,
      (∀ r<c, a r (d+1) ≤ Q^d ∧ ∀ t, bucket h b (s+t*Q) y c r =
        ∑ i ∈ range (d+2),a r i * t.choose i) ∧
      period k * (∑ r ∈ range c,a r (d+1)) = Q^(d+1) ∧
      ((∃ v,c=3^v) → ∀ r<c,a r (d+1)=Q^d) := by
  have bound : U h b < 3^K h b := by simpa using (block h b 1).2 (by simpa using hb)
  have rows (r : ℕ) : ∃ p : ℕ → ℕ, r<c → p (d+1) ≤ Q^d ∧ ∀ t,
      bucket h b (s+t*Q) y c r = ∑ i ∈ range (d+2), p i * t.choose i := by
    by_cases lt : r<c
    · obtain ⟨w,hw⟩ := tag cy h b r hb lt
      obtain ⟨a,ha,p,hp,e⟩ := affected cy y d g _ _ (U h b+3^K h b*w) s bound hd
      refine ⟨p,fun _ => ⟨hp.le.trans ha,fun t => ?_⟩⟩
      rw [reGroup cy _ _ _ _ _ _ w hb rfl hw]
      exact e t
    · exact ⟨fun _ => 0,fun h => False.elim (lt h)⟩
  choose a ha using rows
  have eq := mass cy h b y s d hb hd g (fun r => a r (d+1))
    (fun r hr => ⟨a r,rfl,(ha r hr).2⟩)
  exact ⟨a,ha,eq,saturated cy (by omega) d _ eq (fun r hr => (ha r hr).1)⟩

end LingzeFilter
open LingzeFilter


theorem Conjectures.Collatz.CensusOddFilter : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let U : ℕ → ℕ → Prop := fun k y => 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0; let q : ℕ → ℕ := fun j => if j = 0 then 1 else 2 * 3 ^ (j - 1); let G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun h b m y c r => ((I (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = y ∧ x % c = r)).card; ∀ h b k y : ℕ, b < 2 ^ h → K h b < k → U k y → ∀ c Q : ℕ, c % 2 = 1 → 0 < Q → Nat.ModEq (c * 3 ^ k) (2 ^ Q) 1 → (∀ j : ℕ, 0 < j → j < Q → ¬ Nat.ModEq (c * 3 ^ k) (2 ^ j) 1) → ∀ s : ℕ, s < Q → (let d := k - K h b; ∃ a : ℕ → ℕ → ℕ, (∀ r : ℕ, r < c → a r d ≤ Q ^ (d - 1) ∧ ∀ t : ℕ, G h b (s + t * Q) y c r = ∑ i ∈ Finset.range (d + 1), a r i * Nat.choose t i) ∧ q k * (∑ r ∈ Finset.range c, a r d) = Q ^ d ∧ ((∃ v : ℕ, c = 3 ^ v) → ∀ r : ℕ, r < c → a r d = Q ^ (d - 1))))) := by
  intro t0 u0 i0 w0 k0 u q G h b k y hb hk good c Q odd pos eq sm s _hs
  change K h b < k at hk
  have cy : Cycle c k Q := ⟨odd,pos,eq,sm⟩
  let d := k-K h b-1
  obtain ⟨a,ha,he,hp⟩ := finish cy h b y s d hb (by unfold d;omega) good
  have hq : q k=period k := by
    change (if k=0 then 1 else 2*3^(k-1)) = _
    rw [ite_eq_right (by omega)]
    rfl
  have same (m r : ℕ) : G h b m y c r=bucket h b m y c r := by
    unfold bucket row
    change ((I (h+m)).filter fun x => x % 2^h=b ∧ U (h+m) x=y ∧ x % c=r).card = _
    rw [filter_filter]
    simp only [and_assoc]
  have val : k-K h b=d+1 := by unfold d;omega
  refine ⟨a,?_,?_,?_⟩
  · intro r hr
    change a r (k-K h b) ≤ Q^(k-K h b-1) ∧ _
    simp only [show k0 h b=K h b from rfl,val,Nat.add_sub_cancel,same]
    exact ha r hr
  · change q k*(∑ r ∈ range c,a r (k-K h b)) = Q^(k-K h b)
    rw [hq,val]
    exact he
  · intro hc r hr
    change a r (k-K h b)=Q^(k-K h b-1)
    rw [val,Nat.add_sub_cancel]
    exact hp hc r hr
