import Mathlib

-- Trdeg and chart helpers adapted from ModelOrderedPairOrbit by @zhengzangw,
-- CGandGameEngineLearner/goldbach-proofs 9e6f18395a (Apache-2.0).
open Cardinal Algebra MvPolynomial
namespace ImmBase

theorem generic {m : ℕ} {K F L : Type} [Field K] [Field F] [Field L]
    [CharZero K] [CharZero F] [CharZero L] [Algebra K L] [Algebra F L]
    [Algebra.IsAlgebraic ℚ K]
    [Algebra (MvPolynomial (Fin m) ℚ) F] [IsFractionRing (MvPolynomial (Fin m) ℚ) F] :
    AlgebraicIndependent K (fun i : Fin m =>
      algebraMap F L (algebraMap (MvPolynomial (Fin m) ℚ) F (X i))) := by
  have h := (algebraicIndependent_X (Fin m) ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ _ F) (IsFractionRing.injective _ F)
  exact (h.map' (f := IsScalarTower.toAlgHom ℚ F L) (algebraMap F L).injective).extendScalars K

variable {K A B : Type} [CommRing K] [IsDomain K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

theorem faithful [IsDomain A] [IsDomain B] [FaithfulSMul K A] [FaithfulSMul K B] (f : A →ₐ[K] B) (hf : Function.Surjective f)
    (fin : trdeg K A < ℵ₀) (le : trdeg K A ≤ trdeg K B) : Function.Injective f := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K B
  choose x hx using fun i : s => hf i.val
  have eq : f ∘ x = Subtype.val := funext hx
  have hi : AlgebraicIndependent K x := AlgebraicIndependent.of_comp f (eq.symm ▸ hs.1)
  have hb : IsTranscendenceBasis K x :=
    hi.isTranscendenceBasis_of_trdeg_le fin (le.trans_eq hs.cardinalMk_eq_trdeg.symm)
  have := hb.isAlgebraic
  apply (injective_iff_map_eq_zero f).mpr
  intro a ha
  by_contra hn
  obtain ⟨r,hr,t,he⟩ := (Algebra.IsAlgebraic.isAlgebraic
    (R := adjoin K (Set.range x)) a).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hn)
  obtain ⟨p,hp⟩ := (show r.val ∈ (aeval x : MvPolynomial s K →ₐ[K] A).range by rw [aeval_range]; exact r.property)
  change aeval x p = r.val at hp
  have h0 : aeval (f ∘ x) p = 0 := by
    change aeval (fun i => f (x i)) p = 0
    rw [← comp_aeval_apply, hp]
    change f (algebraMap (adjoin K (Set.range x)) A r) = 0
    rw [he,map_mul,ha,zero_mul]
  rw [eq] at h0
  have ep := (algebraicIndependent_iff_injective_aeval.mp hs.1) (h0.trans (map_zero _).symm)
  apply hr
  apply Subtype.ext
  rw [← hp,ep,map_zero]
  rfl

theorem lower {L ι : Type} [Field L] [Algebra K L] [FaithfulSMul K L] (S : Subalgebra K L)
    {c : ι → L} (hi : AlgebraicIndependent K c) (h : ∀ i, IsAlgebraic S (c i)) :
    #ι ≤ trdeg K S := by
  let U := adjoin S (Set.range c)
  have hu : Algebra.IsAlgebraic S U := by
    rw [← Subalgebra.isAlgebraic_iff, isAlgebraic_adjoin_iff]
    rintro _ ⟨i,rfl⟩
    exact h i
  let d : ι → U := fun i => ⟨c i, subset_adjoin (Set.mem_range_self i)⟩
  have hd : AlgebraicIndependent K d :=
    AlgebraicIndependent.of_comp (U.val.restrictScalars K) hi
  have : FaithfulSMul S U := (faithfulSMul_iff_algebraMap_injective S U).mpr (by
    intro a b h
    exact Subtype.ext (congrArg (fun t : U => (t : L)) h))
  have e := trdeg_add_eq K S (A := U)
  rw [trdeg_eq_zero (R := S) (A := U), add_zero] at e
  exact hd.cardinalMk_le_trdeg.trans_eq e.symm

theorem bound [IsDomain A] [IsDomain B] [Algebra A B] [FaithfulSMul A B] {m : ℕ}
    (f : MvPolynomial (Fin (m+1)) A →ₐ[A] B) (hf : Function.Surjective f)
    (hn : ¬Function.Injective f) : trdeg A B ≤ (m : Cardinal) := by
  by_contra! h
  apply hn
  have e : trdeg A (MvPolynomial (Fin (m+1)) A) = (m : Cardinal) + 1 := by simp
  apply faithful f hf
  · rw [e, ← Nat.cast_succ]
    exact natCast_lt_aleph0
  rw [e]
  exact natCast_add_one_le_iff.mpr h
end ImmBase

namespace ImmBase
theorem rigid {K T L ι J : Type} [Field K] [CommRing T] [IsDomain T] [Algebra K T]
    [Field L] [Algebra K L] [Finite J]
    (g : MvPolynomial ι T →ₐ[K] L) (h : trdeg K T ≤ 2) (size : 2 + #ι = #J)
    {c : J → L} (hi : AlgebraicIndependent K c) (hc : ∀ i, IsAlgebraic g.range (c i)) :
    Function.Injective g ∧ trdeg K T = 2 := by
  have e := trdeg_add_eq K T (A := MvPolynomial ι T)
  rw [trdeg_of_isDomain, lift_id] at e
  have lo := lower g.range hi hc
  have up := trdeg_le_of_surjective g.rangeRestrict g.rangeRestrict_surjective
  have eq := calc
    trdeg K (MvPolynomial ι T) = trdeg K T + #ι := e.symm
    _ ≤ 2 + #ι := add_le_add_left h _
    _ = #J := size
  constructor
  · have fin := eq.trans_lt mk_lt_aleph0
    have inj := faithful g.rangeRestrict g.rangeRestrict_surjective fin (eq.trans lo)
    exact fun _ _ he => inj (Subtype.ext he)
  · have fin : #ι < ℵ₀ := (add_lt_aleph0_iff.mp (size.trans_lt mk_lt_aleph0)).2
    apply le_antisymm h
    have le := lo.trans up
    rw [← size, ← e] at le
    obtain ⟨n,en⟩ := lt_aleph0.mp fin
    obtain ⟨m,em⟩ := lt_aleph0.mp (h.trans_lt ofNat_lt_aleph0)
    rw [en,em] at le
    have l : 2+n ≤ m+n := by exact_mod_cast le
    rw [em]
    exact_mod_cast (Nat.le_of_add_le_add_right l)
end ImmBase

namespace ImmBase
open Cardinal Algebra MvPolynomial
variable {K T L : Type} [Field K] [CommRing T] [Algebra K T] [Field L] [Algebra K L]
    {n : ℕ}

abbrev Ix (j : Fin n) := Bool × {i : Fin n // i ≠ j}
def row (b : Bool) (i : Fin n) : Fin (n+n) := if b then i.natAdd n else i.castAdd n

theorem rows (P : Fin (n+n) → Prop) (h : ∀ b i, P (row b i)) : ∀ k, P k :=
  Fin.addCases (h false) (h true)

theorem size (j : Fin n) : 2 + #(Ix j) = #(Fin (n+n)) := by
  have e : Fintype.card {i : Fin n // i ≠ j} = n - 1 := by
    simp
  simp only [Ix, mk_fintype, Fintype.card_prod, Fintype.card_bool,e,Fintype.card_fin]
  have h : 2 + 2 * (n - 1) = n + n := by have := j.isLt; omega
  exact_mod_cast h

noncomputable def chart (p : T →ₐ[K] L) (c : Fin (n+n) → L) (j : Fin n) :
    MvPolynomial (Ix j) T →ₐ[K] L := aevalTower p (fun a => c (row a.1 a.2.val))

noncomputable def varAt (j : Fin n) (b : Bool) (i : Fin n) : MvPolynomial (Ix j) T :=
  if h : i ≠ j then X (b,⟨i,h⟩) else 0

noncomputable def num (d : Fin n → T) (j : Fin n) (b : Bool) (i : Fin n) :
    MvPolynomial (Ix j) T :=
  if i = j then -∑ k ∈ Finset.univ.erase j, varAt j b k * C (d k)
  else varAt j b i * C (d j)

theorem solve (p : T →ₐ[K] L) (c : Fin (n+n) → L) (d : Fin n → T) (j : Fin n)
    (h : ∀ b, ∑ i, c (row b i) * p (d i) = 0) (b : Bool) (i : Fin n) :
    chart p c j (num d j b i) = c (row b i) * p (d j) := by
  by_cases hi : i = j
  · subst i
    rw [num, ite_eq_left rfl, map_neg,map_sum]
    have e := (Finset.add_sum_erase Finset.univ (fun k => c (row b k) * p (d k))
      (Finset.mem_univ j)).trans (h b)
    rw [eq_neg_of_add_eq_zero_left e]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp [varAt,(Finset.mem_erase.mp hk).1,chart]
  · simp [num,hi,varAt,chart]

theorem chartInj [IsDomain T] (p : T →ₐ[K] L) (c : Fin (n+n) → L) (d : Fin n → T)
    (j : Fin n) (hj : p (d j) ≠ 0) (h : ∀ b, ∑ i, c (row b i) * p (d i) = 0)
    (ht : trdeg K T ≤ 2) (hi : AlgebraicIndependent K c) :
    Function.Injective (chart p c j) ∧ trdeg K T = 2 := by
  apply rigid _ ht (size j) hi
  apply rows
  intro b i
  let S := (chart p c j).range
  have alg (z) : IsAlgebraic S (chart p c j z) :=
    isAlgebraic_algebraMap (R := S) ⟨_,z,rfl⟩
  have hd : IsAlgebraic S (p (d j)) := by simpa [chart] using alg (C (d j))
  have hn := alg (num d j b i)
  rw [solve p c d j h] at hn
  simpa [mul_assoc,hj] using hn.mul hd.inv
end ImmBase

namespace ImmBase
open MvPolynomial
abbrev Plane (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev ZP := MvPolynomial (Fin 2) ℤ
noncomputable def base (K : Type) [Field K] (p : ZP) : Plane K :=
  MvPolynomial.map (Int.castRingHom K) p
noncomputable def atPoint {L : Type} [Field L] (p : ZP) (x : L × L) : L :=
  aeval ![x.1,x.2] p
noncomputable def pt (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]
    (x : L × L) : Plane K →ₐ[K] L := aeval ![x.1,x.2]

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
theorem evaluate (x : L × L) (p : ZP) : pt K x (base K p) = atPoint p x := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pt,base,atPoint]
  | add p q hp hq => simp only [pt,base,atPoint,map_add] at *
                     rw [hp,hq]
  | mul_X p i hp => simp only [pt,base,atPoint,map_mul,map_X,aeval_X] at *
                    rw [hp]
end ImmBase
open ImmBase

theorem countImm {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (P : ZP) (hp : base K P ≠ 0) (u : L × L) (hu : atPoint P u = 0)
    (c : Fin (n+n) → L) (hi : AlgebraicIndependent K c)
    (d : Fin n → ZP) (hne : ∃ i, atPoint (d i) u ≠ 0)
    (h : ∀ b, ∑ i, c (row b i) * atPoint (d i) u = 0) : False := by
  let f := pt K u
  let p := f.range.val
  let a : Fin n → f.range := fun i => f.rangeRestrict (base K (d i))
  have e (i) : p (a i) = atPoint (d i) u := evaluate u _
  have hn : ¬Function.Injective f.rangeRestrict := by
    intro hin
    apply hp
    apply hin
    rw [map_zero]
    exact Subtype.ext ((evaluate (K := K) u P).trans hu)
  have ht : trdeg K f.range ≤ 1 := by
    simpa using bound (m := 1) f.rangeRestrict f.rangeRestrict_surjective hn
  obtain ⟨j,hj⟩ := hne
  have hz : ∀ b, ∑ i, c (row b i) * p (a i) = 0 := by simp only [e]; exact h
  have he := (chartInj p c a j (by rwa [e]) hz (ht.trans one_le_two) hi).2
  exact (not_le_of_gt (one_lt_two : (1 : Cardinal) < 2)) (he ▸ ht)

lemma tangent_ne {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] {n : ℕ}
    (P D : ZP) (r : Fin n → ZP) (hir : Irreducible (base K P))
    (sep : ∀ k : Fin 2, ∃ i, ∀ x : K × K, atPoint P x = 0 → atPoint D x ≠ 0 →
      atPoint (r i) x / atPoint D x = ![x.1,x.2] k)
    (u : L × L) (hu : atPoint P u = 0) (hd : atPoint D u ≠ 0)
    (sm : ∃ i : Fin 2, atPoint (pderiv i P) u ≠ 0) :
    let tan := fun a : ZP => atPoint (pderiv 1 P) u * atPoint (pderiv 0 a) u -
      atPoint (pderiv 0 P) u * atPoint (pderiv 1 a) u
    ∃ i, tan (r i) * atPoint D u - atPoint (r i) u * tan D ≠ 0 := by
  intro tan
  let I : Ideal (Plane K) := Ideal.span {base K P}
  have hI : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hir.prime
  have hn : ¬ base K P ∣ base K D := by
    rintro ⟨q,hq⟩
    apply hd
    rw [← evaluate (K := K),hq,map_mul,evaluate,hu,zero_mul]
  have aux (k : Fin 2) : ∃ i, tan (r i) * atPoint D u - atPoint (r i) u * tan D =
      (atPoint (pderiv 1 P) u * pt K u (pderiv 0 (X k)) -
       atPoint (pderiv 0 P) u * pt K u (pderiv 1 (X k))) * atPoint D u ^ 2 := by
    obtain ⟨i,hi⟩ := sep k
    refine ⟨i, ?_⟩
    have hm : base K D * (base K (r i) - X k * base K D) ∈ I := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) I]
      apply mem_vanishingIdeal_iff.mpr
      intro x hx
      have ex : ![x 0,x 1] = x := by funext j; fin_cases j <;> rfl
      have ev (p : ZP) : aeval x (base K p) = atPoint p (x 0,x 1) := by
        rw [← evaluate (K := K)]
        simp only [pt,ex]
      have eP := hx (base K P) (Ideal.subset_span (Set.mem_singleton _))
      rw [ev] at eP
      rw [map_mul,ev]
      by_cases hD : atPoint D (x 0,x 1) = 0
      · rw [hD,zero_mul]
      rw [map_sub,map_mul,aeval_X,ev,ev,(div_eq_iff hD).mp (hi _ eP hD)]
      simp only [ex,sub_self,mul_zero]
    obtain ⟨q,hq⟩ := (hir.prime.dvd_or_dvd (Ideal.mem_span_singleton.mp hm)).resolve_left hn
    have hv := congrArg (pt K u) hq
    simp only [map_sub,map_mul,evaluate,hu,zero_mul,sub_eq_zero] at hv
    have dp (j : Fin 2) (a : ZP) : pderiv j (base K a) = base K (pderiv j a) :=
      MvPolynomial.pderiv_map
    have diff (j : Fin 2) := congrArg (fun a : Plane K => pt K u (pderiv j a)) hq
    have eqd (j : Fin 2) : atPoint (pderiv j (r i)) u =
        atPoint (pderiv j P) u * pt K u q +
          (pt K u (pderiv j (X k)) * atPoint D u + pt K u (X k) * atPoint (pderiv j D) u) := by
      apply sub_eq_iff_eq_add.mp
      simpa only [map_sub,pderiv_mul,dp,map_mul,map_add,evaluate,hu,zero_mul,add_zero] using diff j
    dsimp only [tan]
    rw [eqd 0,eqd 1,hv]
    ring
  obtain ⟨j,hj⟩ := sm
  fin_cases j
  · obtain ⟨i,hi⟩ := aux 1
    refine ⟨i, ?_⟩
    rw [hi,pderiv_X_self,pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      map_zero,map_one,mul_zero,mul_one,zero_sub]
    exact mul_ne_zero (neg_ne_zero.mpr hj) (pow_ne_zero _ hd)
  · obtain ⟨i,hi⟩ := aux 0
    refine ⟨i, ?_⟩
    rw [hi,pderiv_X_self,pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      map_one,map_zero,mul_one,mul_zero,sub_zero]
    exact mul_ne_zero hj (pow_ne_zero _ hd)

set_option synthInstance.maxSize 2048 in

theorem Conjectures.CenterManuscripts.ModelGenericImmersion : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let marked := fun l => ∃ v p q, absq v ∧ iso l v p q ∧ ∃ u ∈ Z v, ¬ bad v u; ∀ l, one l → (∃ u, bad l u) → ¬ marked l → let n := (poly l).totalDegree; let A := List (ℤ × ℕ × ℕ); ∀ (D : A) (r : Fin n → A), let V := {u : K × K | ev l u = 0 ∧ ev D u ≠ 0}; let s := fun (i : Fin n) (u : V) => ev (r i) u.val / ev D u.val; (V.Nonempty ∧ (∃ i : Fin n, ∀ u : V, s i u = 1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.2) ∧ ∀ k : ℕ, 1 ≤ k → Module.finrank K (Submodule.span K (Set.range (fun j : Fin k → Fin n => fun u : V => ∏ i : Fin k, s (j i) u))) = k * n) → let m := n + n; let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∀ g : MvPolynomial (Fin 2) R, ((MvPolynomial.map (algebraMap R F) g).totalDegree = n ∧ ∀ (x : Fin m → ℚ) (u : V), let y := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.castAdd n i))) * s i u; let z := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.natAdd n i))) * s i u; MvPolynomial.aeval ![y,z] (MvPolynomial.map (MvPolynomial.eval x) g) = 0) → let T := insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g)); let L := AlgebraicClosure F; let W := {u : L × L | ∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (algebraMap R F) f) = 0}; let evalL := fun (a : A) (u : L × L) => MvPolynomial.aeval ![u.1,u.2] (poly a); let Y := {u : L × L | evalL l u = 0 ∧ evalL D u ≠ 0}; let t := fun (i : Fin n) (u : L × L) => evalL (r i) u / evalL D u; let c := fun j : Fin m => algebraMap F L (algebraMap R F (MvPolynomial.X j)); let f := fun u : L × L => (∑ i : Fin n, c (Fin.castAdd n i) * t i u, ∑ i : Fin n, c (Fin.natAdd n i) * t i u); let der := fun (a : A) (u : L × L) (i : Fin 2) => MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly a)); let sm := fun (u : L × L) => ∃ i : Fin 2, der l u i ≠ 0; let tan := fun (u : L × L) (a : A) => der l u 1 * der a u 0 - der l u 0 * der a u 1; let v := fun (u : L × L) (i : Fin n) => tan u (r i) * evalL D u - evalL (r i) u * tan u D; let reg := fun u => (∑ i : Fin n, c (Fin.castAdd n i) * v u i) ≠ 0 ∨ (∑ i : Fin n, c (Fin.natAdd n i) * v u i) ≠ 0; ∀ u ∈ Y, sm u → reg u) := by
  classical
  intro poly Z absq high K par one bad M ev U act iso marked l hl _ _ n A D r V s hs m R F g hg T L W evalL Y t c f der sm tan v reg u hu hsm
  let : Algebra K L := (IsAlgClosed.lift : K →ₐ[ℚ] L).toRingHom.toAlgebra
  let P := poly l
  let B := poly D
  let rr : Fin n → ZP := poly ∘ r
  have sep : ∀ k : Fin 2, ∃ i, ∀ x : K × K, atPoint P x = 0 → atPoint B x ≠ 0 →
      atPoint (rr i) x / atPoint B x = ![x.1,x.2] k := by
    intro k
    have h : ∃ i, ∀ u : V, s i u = ![u.val.1,u.val.2] k := by
      fin_cases k
      · exact hs.2.2.1
      · exact hs.2.2.2.1
    obtain ⟨i,hi⟩ := h
    exact ⟨i, fun x hx hd => hi ⟨x,hx,hd⟩⟩
  have hi : AlgebraicIndependent K c := generic (K := K) (F := F) (L := L) (m := m)
  have ee (a : ZP) : MvPolynomial.aeval ![u.1,u.2] a = atPoint a u := by
    unfold atPoint
    congr 2 <;> exact Subsingleton.elim _ _
  have hp : atPoint P u = 0 := (ee P).symm.trans hu.1
  have hD : atPoint B u ≠ 0 := by rw [← ee]; exact hu.2
  have hsm' : ∃ i : Fin 2, atPoint (pderiv i P) u ≠ 0 := by
    simp only [← ee]
    exact hsm
  have hne := tangent_ne (K := K) P B rr hl.1 sep u hp hD hsm'
  let Tn := fun a : ZP => pderiv 1 P * pderiv 0 a - pderiv 0 P * pderiv 1 a
  let d := fun i => Tn (rr i) * B - rr i * Tn B
  have hform (i) : atPoint (d i) u =
      (atPoint (pderiv 1 P) u * atPoint (pderiv 0 (rr i)) u - atPoint (pderiv 0 P) u *
      atPoint (pderiv 1 (rr i)) u) * atPoint B u - atPoint (rr i) u *
      (atPoint (pderiv 1 P) u * atPoint (pderiv 0 B) u - atPoint (pderiv 0 P) u *
      atPoint (pderiv 1 B) u) := by simp only [d,Tn,atPoint,map_sub,map_mul]
  have hd : ∃ i, atPoint (d i) u ≠ 0 := by simp only [hform]; exact hne
  have he (i) : atPoint (d i) u = v u i := by
    rw [hform]
    simp only [← ee]
    rfl
  unfold reg
  by_contra! hz
  apply countImm P hl.1.ne_zero u hp c hi d hd
  intro b
  simp only [he]
  cases b
  · exact hz.1
  · exact hz.2

