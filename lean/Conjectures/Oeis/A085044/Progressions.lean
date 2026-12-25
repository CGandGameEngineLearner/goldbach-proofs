import Mathlib
import Conjectures.Oeis.A085044.Coordinates
import Conjectures.Oeis.A085044.Estimates
import Conjectures.Oeis.A085044.Layers

/- SPDX-License-Identifier: Apache-2.0 -/

/- Allocate -/

namespace Winter
open Finset SieveStart Concrete FiveBox Simultaneous

theorem pack_prime (k N : ℕ) :
    ∃ T : Word → Finset ℕ, (∀ g, (T g).card = k) ∧
      (∀ g, ∀ p ∈ T g, Nat.Prime p ∧ N < p) ∧
      ∀ g h, ∀ p ∈ T g, p ∈ T h → g = h := by
  obtain ⟨f,inj,pr,gt⟩ := newPrimes (Word × Fin k) N
  let t (g : Word) (i : Fin k) := f (g,i)
  refine ⟨fun g => univ.image (t g), ?_, ?_, ?_⟩
  · intro g
    rw [card_image_of_injective _ (show Function.Injective (t g) from
      fun x y h => (Prod.mk.inj (inj h)).2),card_univ,Fintype.card_fin]
  · intro g p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨pr _,gt _⟩
  · intro g h p hp hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,he⟩ := mem_image.mp hq
    exact (Prod.mk.inj (inj he.symm)).1

theorem all_cap {ι : Type} [Fintype ι] (f : ι → ℕ) :
    ∃ N, ∀ i, f i ≤ N :=
  ⟨univ.sup f,fun i => le_sup (f := f) (mem_univ i)⟩

theorem merge_exists {ι : Type} [Fintype ι] (Y : ℕ) (T : ι → Finset ℕ) :
    ∃ s : Finset ℕ, ∀ p, p ∈ s ↔ p ∈ smalls Y ∨ ∃ i, p ∈ T i :=
  ⟨smalls Y ∪ univ.biUnion T,by simp⟩

variable {n : ℕ}
structure Packet (A : Seed n) where
  N : ℕ
  big : A.Y ≤ N
  offs : ∀ g i, (offset A.r A.W g i).natAbs * 2 ≤ N
  delta_bd : ∀ g, delta A.W g ≤ N
  T : Word → Finset ℕ
  count : ∀ g, (T g).card = 113072
  info : ∀ g, ∀ p ∈ T g, Nat.Prime p ∧ N < p
  uniq : ∀ g h, ∀ p ∈ T g, p ∈ T h → g = h
  primes : Finset ℕ
  spec : ∀ p, p ∈ primes ↔ p ∈ smalls N ∨ ∃ i, p ∈ T i

theorem packet_exists (A : Seed n) : Nonempty (Packet A) := by
  let f (z : Word × Layer) := (offset A.r A.W z.1 z.2).natAbs * 2
  obtain ⟨X,hx⟩ := all_cap f
  obtain ⟨Y,hy⟩ := all_cap (delta A.W)
  let N := A.Y + X + Y
  obtain ⟨T,ct,it,ut⟩ := pack_prime 113072 N
  obtain ⟨s,h⟩ := merge_exists N T
  refine ⟨⟨N,by unfold N; omega,?_,?_,T,ct,it,ut,s,h⟩⟩
  · exact fun g i => (hx (g,i)).trans (by unfold N; omega)
  · exact fun g => (hy g).trans (by unfold N; omega)

namespace Packet
variable {A : Seed n} (B : Packet A)
def named (A : Seed n) := univ.image A.q
noncomputable def head (A : Seed n) (g : Word) (p : ℕ) : ℕ :=
  if p ∈ named A then A.u (Function.invFun A.q p) g else 0
noncomputable def exponent (g : Word) (p : ℕ) := head A g p + if p ∈ B.T g then 1 else 0

theorem head_eq (g : Word) (b : Blocks) : head A g (A.q b) = A.u b g := by
  have he : A.q b ∈ named A := mem_image_of_mem _ (mem_univ b)
  rw [head, ite_eq_left he, Function.leftInverse_invFun A.iq b]

theorem inP : smalls A.Y ⊆ B.primes :=
  fun _ hp => (B.spec _).mpr <| Or.inl (inSm.mpr ⟨(inSm.mp hp).1,(inSm.mp hp).2.trans B.big⟩)

theorem inT (g : Word) : B.T g ⊆ B.primes :=
  fun _ hp => (B.spec _).mpr (Or.inr ⟨g,hp⟩)

theorem named_small : named A ⊆ smalls A.Y := by
  intro p hp
  obtain ⟨b,_,rfl⟩ := mem_image.mp hp
  exact inSm.mpr ⟨A.pq b,A.yq b⟩

theorem prime : ∀ p ∈ B.primes, Nat.Prime p := by
  intro p hp
  rcases (B.spec _).mp hp with h | h
  · exact (inSm.mp h).1
  obtain ⟨g,hg⟩ := h
  exact (B.info g p hg).1

theorem coarse : ∀ p : ℕ, Nat.Prime p → p ∉ B.primes → B.N < p := by
  intro p pr hp
  exact lt_of_not_ge (fun h => hp ((B.spec _).mpr <| Or.inl (inSm.mpr ⟨pr,h⟩)))

theorem product (g : Word) : moduli B.primes (B.exponent g) =
    (∏ b : Blocks, (A.q b)^(A.u b g)) * ∏ p ∈ B.T g, p := by
  unfold moduli exponent
  simp only [pow_add,prod_mul_distrib]
  apply congrArg₂ Nat.mul
  · rw [← prod_subset (named_small.trans B.inP)
      (fun p _ hp => by simp only [head, ite_eq_right hp,pow_zero])]
    unfold named
    rw [prod_image A.iq.injOn]
    exact prod_congr rfl (fun b _ => by rw [head_eq])
  · rw [← prod_subset (B.inT g) (fun p _ hp => by simp [hp])]
    exact prod_congr rfl (fun p hp => by simp [hp])
end Packet
end Winter

/- Tune -/

namespace Winter
open Finset SieveStart Concrete FiveBox Simultaneous
namespace Packet
variable {n : ℕ} {A : Seed n} (B : Packet A)

theorem hit_unique {p a : ℕ} (hp : B.N < p) (g h : Word)
    (dg : p ∣ a + delta A.W g) (dh : p ∣ a + delta A.W h) : g = h := by
  have eq : delta A.W g ≡ delta A.W h [MOD p] :=
    Nat.ModEq.add_left_cancel (Nat.ModEq.refl a)
      ((Nat.modEq_zero_iff_dvd.mpr dg).trans (Nat.modEq_zero_iff_dvd.mpr dh).symm)
  apply A.di
  rw [Nat.ModEq, Nat.mod_eq_of_lt ((B.delta_bd g).trans_lt hp),
    Nat.mod_eq_of_lt ((B.delta_bd h).trans_lt hp)] at eq
  exact eq

theorem exp_short (g : Word) {p : ℕ} (h : p ≤ B.N) :
    B.exponent g p = head A g p := by
  have ne : p ∉ B.T g := fun t => not_lt_of_ge h (B.info _ _ t).2
  simp [exponent, ne]

theorem exp_lt (g : Word) (p : ℕ) : B.exponent g p < liftExp n p := by
  apply lt_of_lt_of_le _ (leLift n p)
  by_cases q : p ∈ named A
  · obtain ⟨b,_,rfl⟩ := mem_image.mp q
    rw [B.exp_short g ((A.yq b).trans B.big), head_eq]
    exact A.ub _ _
  simp only [exponent,head,ite_eq_right q]
  split <;> decide

theorem ensure (p : ℕ) : ∃ a : ℕ, p ∈ B.primes →
    ((p ∈ smalls A.Y → (∀ b, p ≠ A.q b) → a = 1) ∧
    (∀ b, p = A.q b → a = 0) ∧
    ∀ g, Exact p (B.exponent g p) (a+delta A.W g)) := by
  by_cases hs : p ∈ B.primes
  case neg => exact ⟨0,fun hp => (hs hp).elim⟩
  have pr := B.prime p hs
  by_cases q : p ∈ named A
  · obtain ⟨b,_,rfl⟩ := mem_image.mp q
    refine ⟨0,fun _ => ⟨fun _ h => (h b rfl).elim, fun _ _ => rfl,?_⟩⟩
    intro g
    rw [B.exp_short g ((A.yq b).trans B.big), head_eq]
    exact A.rootQ b 0 (dvd_zero _) g
  have neq : ∀ b, p ≠ A.q b :=
    fun b h => q (mem_image.mpr ⟨b,mem_univ _,h.symm⟩)
  have hn : ∀ b, p = A.q b → False := neq
  have nz (g : Word) : head A g p = 0 := by simp [head,q]
  by_cases h : p ≤ A.Y
  · have sm := inSm.mpr ⟨pr,h⟩
    refine ⟨1,fun _ => ⟨fun _ _ => rfl,fun b hb => (hn b hb).elim,?_⟩⟩
    intro g
    have dvd : p ∣ delta A.W g := Finset.dvd_sum fun i _ =>
      dvd_trans (dvd_pow_self _ (by have := leLift n p; omega : liftExp n p ≠ 0))
        (A.plain p sm neq i _)
    rw [B.exp_short g (h.trans B.big),nz]
    simp only [Exact,pow_zero,one_dvd,zero_add,pow_one,true_and]
    exact fun eq => pr.not_dvd_one ((Nat.dvd_add_left dvd).mp eq)
  have nsm : p ∉ smalls A.Y := fun hp => h (inSm.mp hp).2
  by_cases h' : p ≤ B.N
  · obtain ⟨a,ha⟩ := avoid (fun _ => 1) (delta A.W) p pr
      (A.yword.trans_lt (lt_of_not_ge h)) (fun _ => pr.not_dvd_one)
    refine ⟨a,fun _ => ⟨fun h0 => (nsm h0).elim,fun b hb => (hn b hb).elim,?_⟩⟩
    intro g
    rw [B.exp_short g h',nz]
    rw [add_comm a]
    simpa only [Exact,pow_zero,one_dvd,zero_add,pow_one,true_and,mul_one] using ha g
  have gt := lt_of_not_ge h'
  have : p ∉ smalls B.N := fun hp => h' (inSm.mp hp).2
  obtain ⟨g,hg⟩ := ((B.spec p).mp hs).resolve_left this
  let a := p - delta A.W g
  have eq : a + delta A.W g = p :=
    Nat.sub_add_cancel ((B.delta_bd g).trans gt.le)
  refine ⟨a,fun _ => ⟨fun h0 => (nsm h0).elim,fun b hb => (hn b hb).elim,?_⟩⟩
  intro i
  rw [exponent,nz,zero_add]
  by_cases hi : p ∈ B.T i
  · rw [ite_eq_left hi, B.uniq i g p hi hg, eq]
    exact ⟨by simp, fun hd =>
      (not_le_of_gt (pow_lt_pow_right₀ pr.one_lt (by decide : 1 < 1+1)))
        (by rw [pow_one]; exact Nat.le_of_dvd pr.pos hd)⟩
  rw [ite_eq_right hi]
  simp only [Exact,pow_zero,one_dvd,zero_add,pow_one,true_and]
  intro dv
  exact hi (by rw [B.hit_unique gt i g dv (dvd_of_eq eq.symm)]; exact hg)

end Packet
end Winter

/- LiftSieve -/

namespace Winter
open Finset Concrete Simultaneous SieveStart

theorem congr_sift {V : Type} [Fintype V] [Nonempty V]
    (size : Fintype.card V ≤ (2:ℕ)^2560)
    (x : V → ℕ) (diff : Function.Injective x)
    {S : Finset ℕ} (pr : ∀ p ∈ S, Nat.Prime p)
    (bound : ∀ p : ℕ, Nat.Prime p → p ∉ S → Fintype.card V < p)
    (m a : ℕ → ℕ) (e : V → ℕ → ℕ)
    (bd : ∀ v, ∀ p ∈ S, e v p < m p)
    (val : ∀ v, ∀ p ∈ S, Exact p (e v p) (a p+x v)) (N : ℕ) :
    ∃ P : ℕ, N < P ∧ (∀ p ∈ S, P ≡ a p [MOD p^(m p)]) ∧
      ∃ (Y : V → Finset ℕ) (z : V → Count),
      (∀ v, ∀ p ∈ Y v, p.Prime ∧ p ∉ S) ∧
      (∀ v, (Y v).card = cnt (z v)) ∧
      ∀ v, P+x v = moduli S (e v) * ∏ p ∈ Y v, p := by
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset a (fun p => p^(m p)) S
    (fun p hp => pow_ne_zero _ (pr p hp).ne_zero)
    (fun p hp q hq hn => Nat.coprime_pow_primes _ _ (pr p hp) (pr q hq) hn)
  let T := t + moduli S m
  have mp := positive pr m
  have pt : 0 < T := by unfold T; omega
  have congr (z : ℕ) (p : ℕ) (hp : p ∈ S) :
      T+z*moduli S m ≡ a p [MOD p^m p] := by
    have cm : T+z*moduli S m ≡ t [MOD moduli S m] := by simp [T]
    exact (cm.of_dvd (dvd_prod_of_mem (fun q => q^(m q)) hp)).trans (ht p hp)
  have hv (z : ℕ) (v : V) (p : ℕ) (hp : p ∈ S) :
      (T+z*moduli S m+x v).factorization p = e v p :=
    lift (pr p hp) (by omega) (val v p hp).1 (val v p hp).2 (m p)
      (bd v p hp) ((congr z p hp).add_right (x v))
  obtain ⟨A,B,pa,ha,hb,hunit⟩ := split_affine x pr m e T pt bd hv
  have admiss : ∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ v, ¬p ∣ B v+z*A v := by
    intro p hp
    by_cases c : p ∈ S
    · exact ⟨0,fun v => hunit v 0 p c⟩
    apply avoid A B p hp (bound p hp c)
    intro v dd
    have dvd : p ∣ moduli S m := by rw [ha v];exact dvd_mul_of_dvd_right dd _
    have hle := (hp.dvd_iff_one_le_factorization (positive pr m).ne').mp dvd
    simp only [exponents pr,c,ite_false] at hle
    omega
  have roots : ∀ v w, v ≠ w → B v*A w ≠ B w*A v := by
    have rat (v : V) : (T+x v)*A v = moduli S m*B v := by
      have t' := hb v 0
      simp only [zero_mul,add_zero] at t'
      rw [ha v,t']
      ac_rfl
    intro v w vw he
    have eq : (T+x v)*(A v*A w) = (T+x w)*(A v*A w) := by
      calc
        _ = moduli S m*(B v*A w) := by rw [← mul_assoc,rat v,mul_assoc]
        _ = moduli S m*(B w*A v) := by rw [he]
        _ = _ := by rw [mul_comm (A v),← mul_assoc,← mul_assoc,rat w]
    exact vw (diff (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pa v) (pa w)) eq)))
  obtain ⟨z,hz,h⟩ := Pipeline.sieve_from_estimates size XmasBounds.estimates_all A B pa admiss roots N
  refine ⟨T+z*moduli S m,?_,congr z,fun v => (B v+z*A v).primeFactors,
    fun v => ⟨(B v+z*A v).primeFactors.card-1,?_⟩,?_,?_,?_⟩
  · have := le_mul_of_one_le_right (Nat.zero_le z) mp
    omega
  · have := (h v).2
    omega
  · intro v p hp
    obtain ⟨he,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨he,fun hs => hunit v z p hs hd⟩
  · intro v
    exact (Nat.sub_add_cancel (h v).2.1).symm
  · intro v
    rw [hb,Nat.prod_primeFactors_of_squarefree (h v).1]

end Winter

/- Harvest -/

namespace Winter
open Finset Concrete FiveBox Simultaneous SieveStart

theorem plan_from_seed {n : ℕ} (A : Seed n) : Nonempty (Plan A) := by
  classical
  obtain ⟨B⟩ := packet_exists A
  choose a ha using B.ensure
  have shape : Fintype.card Word ≤ (2:ℕ)^2560 := by
    rw [shapeG,← pow_mul]
  obtain ⟨P,hP,unit,Y,z,prime,num,prod⟩ :=
    congr_sift shape _ A.di B.prime
      (fun p h h' => (A.yword.trans B.big).trans_lt (B.coarse p h h'))
      (liftExp n) a B.exponent (fun g p _ => B.exp_lt g p)
      (fun g p hp => (ha p hp).2.2 g) B.N
  let R (g : Word) := B.T g ∪ Y g
  have away (g : Word) : Disjoint (B.T g) (Y g) :=
    disjoint_left.mpr (fun p ht hy => (prime g p hy).2 (B.inT g ht))
  have decomp (g : Word) : P + delta A.W g =
      (∏ b : Blocks, (A.q b)^(A.u b g)) * ∏ p ∈ R g, p := by
    rw [prod,B.product,mul_assoc]
    unfold R
    rw [prod_union (away g)]
  have dvd (g : Word) (p : ℕ) (h : p ∈ R g) : p ∣ P + delta A.W g := by
    rw [decomp]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => i) h) _
  have inf (g : Word) (p : ℕ) (hp : p ∈ R g) : p.Prime ∧ B.N < p := by
    rcases mem_union.mp hp with ht | hy
    · exact B.info g p ht
    · obtain ⟨pr,ns⟩ := prime g p hy
      exact ⟨pr,B.coarse p pr ns⟩
  refine ⟨⟨B.N,B.big,B.offs,P,hP,?_,?_,R,z,
    fun g p hp => (inf g p hp).1,fun g p hp => (inf g p hp).2,?_,?_,decomp⟩⟩
  · intro p hp ne
    have hi := B.inP hp
    rw [← (ha p hi).1 hp ne]
    exact unit p hi
  · intro b
    have hi := B.inP (inSm.mpr ⟨A.pq b,A.yq b⟩)
    have hc := (unit _ hi).of_dvd (pow_dvd_pow (A.q b) (leLift n _))
    rw [(ha _ hi).2.1 b rfl] at hc
    exact Nat.modEq_zero_iff_dvd.mp hc
  · intro g h ne
    exact disjoint_left.mpr (fun p pg ph =>
      ne (B.hit_unique (inf g p pg).2 g h (dvd _ _ pg) (dvd _ _ ph)))
  · intro g
    unfold R
    rw [card_union_of_disjoint (away g),B.count,num]

end Winter
