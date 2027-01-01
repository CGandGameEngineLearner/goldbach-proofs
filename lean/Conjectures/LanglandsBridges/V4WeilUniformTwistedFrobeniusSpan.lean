import Mathlib
import Conjectures.LanglandsBridges.WeilDensityAllElementComparison
import Conjectures.LanglandsBridges.DanusFiniteWeilExtension

noncomputable section
namespace WeilDensityComparison
open Cyclic
variable {l n : ℕ} [Fact l.Prime] {W G k : Type} [Group W] [Group G] [TopologicalSpace G]
    [NormedField k] {i : W →* G} {d : W →* Multiplicative ℤ}

theorem normOrbit [NormedAlgebra (Padic l) k]
    (R : W →* Mat k n) (z : W) (x : k) (hx : x ≠ 0)
    (m : ℕ) (v : Fin n → k)
    (h : ((Matrix.mulVecLin (R z) - x • 1) ^ m) v = 0) :
    ∃ S : AddSubgroup (Fin n → k), IsCompact (S : Set (Fin n → k)) ∧
      ∀ a : ℤ, (x ^ a)⁻¹ • (R (z ^ a)).mulVec v ∈ S := by
  induction m generalizing v with
  | zero =>
    simp at h
    subst v
    exact ⟨⊥,by simp,fun _ => by simp⟩
  | succ m ih =>
    let u := (R z).mulVec v - x • v
    rw [pow_succ,Module.End.mul_apply] at h
    obtain ⟨S,cs,hs⟩ := ih u h
    let T := (x⁻¹ • (LinearMap.id : Module.End k (Fin n → k))).toAddMonoidHom
    let P : PadicInt l →+ (Fin n → k) := {
      toFun a := (a : Padic l) • v
      map_zero' := by simp
      map_add' a b := by simp [add_smul] }
    have pc : Continuous P := by
      change Continuous (fun a : PadicInt l => (a : Padic l) • v)
      exact continuous_subtype_val.smul continuous_const
    let J := S.map T ⊔ P.range
    have cj : IsCompact (J : Set (Fin n → k)) := by
      have c : IsCompact (S.map T : Set (Fin n → k)) :=
        cs.image (show Continuous T from (continuous_const (y := x⁻¹)).smul (continuous_id (X := Fin n → k)))
      have r : IsCompact (P.range : Set (Fin n → k)) := isCompact_range pc
      have e : (J : Set (Fin n → k)) =
          Set.image2 (· + ·) (S.map T : Set (Fin n → k)) (P.range : Set (Fin n → k)) := by
        ext a
        exact AddSubgroup.mem_sup
      rw [e,← Set.image_prod]
      exact (c.prod r).image continuous_add
    let f := fun a : ℤ => (x ^ a)⁻¹ • (R (z ^ a)).mulVec v
    have step (a : ℤ) : f (a+1) - f a ∈ J := by
      apply AddSubgroup.mem_sup.mpr
      refine ⟨_,AddSubgroup.mem_map.mpr ⟨_,hs a,rfl⟩,0,P.range.zero_mem,?_⟩
      change x⁻¹ • ((x ^ a)⁻¹ • (R (z ^ a)).mulVec u) + 0 = _
      unfold f u
      rw [add_zero,Matrix.mulVec_sub,Matrix.mulVec_smul,smul_sub,smul_sub,
          smul_smul,smul_smul,smul_smul,mul_comm x⁻¹, mul_assoc,inv_mul_cancel₀ hx,mul_one,
          zpow_add₀ hx,zpow_one,mul_inv,zpow_add,zpow_one,map_mul,← Matrix.mulVec_mulVec]
    refine ⟨J,cj,fun a => ?_⟩
    change f a ∈ J
    induction a using Int.induction_on with
    | zero =>
      apply AddSubgroup.mem_sup.mpr
      exact ⟨0,zero_mem _,P 1,⟨1,rfl⟩,by simp [f,P]⟩
    | succ a ha => exact sub_add_cancel (f (↑a+1)) (f ↑a) ▸ J.add_mem (step _) ha
    | pred a ha =>
      have e := step (-↑a-1)
      rw [sub_add_cancel] at e
      simpa using J.sub_mem ha e

/- Generalize the cyclic orbit and expansion arguments in
   WeilDensityAllElementComparison to generalized eigenvectors. -/
theorem cyclic_g (R : W →* Mat k n) (d : W → ℤ)
    (hd : ∀ u v, d (u * v) = d u + d v)
    (hK : IsCompact (R '' {w | d w = 0}))
    (v : Fin n → k) (z : W) (x : k)
    (hp : InCompact (fun a : ℤ => (x^a)⁻¹ • (R (z ^ a)).mulVec v))
    (y : Fin n → k) (hy : y ∈ cyclicSpace R v) :
    InCompact (fun a : ℤ => (x ^ a)⁻¹ • (R (z ^ a)).mulVec y) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,rfl⟩ := hy
    obtain ⟨D,cd,hp⟩ := hp
    let F : Mat k n × (Fin n → k) → (Fin n → k) := fun t => t.1.mulVec ((R w).mulVec t.2)
    have hc : Continuous F := continuous_fst.matrix_mulVec (continuous_const.matrix_mulVec continuous_snd)
    refine ⟨_, (hK.prod cd).image hc, fun a => ⟨(R (z^a*w*(z^a)⁻¹*w⁻¹), (x^a)⁻¹ • (R (z^a)).mulVec v),⟨⟨_,deg_comm hd (z ^ a) w,rfl⟩,hp a⟩,?_⟩⟩
    unfold F
    dsimp only
    rw [Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      ← map_mul,← map_mul,inv_mul_cancel_right,inv_mul_cancel_right,map_mul, ← Matrix.mulVec_mulVec]
  | zero =>
    exact ⟨{0},isCompact_singleton,fun a => by simp⟩
  | add u w _ _ hu hw =>
    simp only [Matrix.mulVec_add, smul_add]
    exact hu.sum hw
  | smul c u _ hu =>
    have he (a : ℤ) : (x ^ a)⁻¹ • (R (z ^ a)).mulVec (c • u) =
        c • ((x ^ a)⁻¹ • (R (z ^ a)).mulVec u) := by
      rw [Matrix.mulVec_smul, smul_comm]
    simp only [he]
    exact hu.image (u := fun y => c • y) (continuous_pi fun j => (continuous_const (y := c)).mul (continuous_apply j))

variable [TopologicalSpace W] [IsTopologicalGroup W] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G]

theorem generalGood {l : ℕ} [Fact l.Prime] [NormedAlgebra (Padic l) k]
    (i : W →* G) (hi : DenseRange i) (hlift : FiniteLift i)
    (d : W →* Multiplicative ℤ) (ho : IsOpen (d.ker : Set W))
    (hk : IsCompact (d.ker : Set W)) (z : W) (hz : degree d z = 1)
    (R : W →* Mat k n) (hR : Continuous R)
    (v : Fin n → k) (x : k) (hx : x ≠ 0) (m : ℕ)
    (he : ((Matrix.mulVecLin (R z) - x • 1) ^ m) v = 0) :
    v ∈ goodSpace i d R := by
  obtain ⟨S,cs,hp⟩ := normOrbit (l := l) R z x hx m v he
  obtain ⟨m,U,t,ht,hu,hr⟩ := embed_stable R _ (cyclic_stable R v)
  have hK : IsCompact (R '' {w | degree d w = 0}) := hk.image hR
  have hb : InCompact (fun a : ℤ => (x ^ a)⁻¹ • U (z ^ a)) := by
    apply compact_restriction R U t ht hu
    rw [hr]
    exact cyclic_g R (degree d) (degree_mul d) hK v z x ⟨_,cs,hp⟩
  obtain ⟨hc,hcpt⟩ := bounded_scaled U d z hz x hx (cont_restrict R U hR t ht hu) hk ho hb
  have hU (a b : Fin m) : Expansion i d (fun w => U w a b) := by
    obtain ⟨F,hF,heF⟩ := extend_entry (l := l) i hi hlift _ hc hcpt a b
    have h (w : W) : x ^ degree d w * F (i w) = U w a b := by
      rw [heF]
      change x ^ degree d w * ((x ^ degree d w)⁻¹ * U w a b) = _
      rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hx), one_mul]
    simpa only [h] using expansion_atom i d hx F hF
  apply same_on_subspace R U t hu hU
  rw [hr]
  exact Submodule.subset_span ⟨1,by simp only [map_one,Matrix.one_mulVec]⟩

theorem general_entries {l : ℕ} [Fact l.Prime] [NormedAlgebra (Padic l) k] [IsAlgClosed k] (i : W →* G) (hi : DenseRange i)
    (hlift : FiniteLift i) (d : W →* Multiplicative ℤ)
    (ho : IsOpen (d.ker : Set W)) (hk : IsCompact (d.ker : Set W))
    (z : W) (hz : degree d z = 1) (a : W →* (Mat k n)ˣ)
    (hc : ∀ j b, Continuous (fun w => (a w).val j b))
    (j b : Fin n) : Expansion i d (fun w => (a w).val j b) := by
  let R := (Units.coeHom _ : (Mat k n)ˣ →* Mat k n).comp a
  have hR : Continuous R := continuous_matrix hc
  have htop : goodSpace i d R = ⊤ := by
    apply top_unique
    let T : Module.End k (Fin n → k) := Matrix.mulVecLin (R z)
    rw [← T.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro x v hv
    obtain ⟨m,_,h⟩ := Module.End.mem_genEigenspace.mp hv
    rw [LinearMap.mem_ker] at h
    by_cases hx : x = 0
    · subst x
      rw [zero_smul,sub_zero] at h
      have inj : Function.Injective T := by
        intro b c e
        have k := congrArg ((R z⁻¹).mulVec) e
        change (R z⁻¹).mulVec ((R z).mulVec b) = (R z⁻¹).mulVec ((R z).mulVec c) at k
        simpa only [Matrix.mulVec_mulVec, ← map_mul,inv_mul_cancel,map_one, Matrix.one_mulVec] using k
      have vz : v = 0 := by
        apply (inj.iterate m)
        simpa [← Module.End.pow_apply] using h
      rw [vz]; exact Submodule.zero_mem _
    exact generalGood (l := l) i hi hlift d ho hk z hz R hR v x hx m h
  have hv : Pi.single b (1 : k) ∈ goodSpace i d R := htop.ge (Submodule.mem_top)
  change Expansion i d (fun w => R w j b)
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using hv j
end WeilDensityComparison
end

namespace WeilDensityComparison
variable {W G k : Type} [Group W] [Group G] [TopologicalSpace G] [NormedField k]
variable [TopologicalSpace W] [IsTopologicalGroup W] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G]
abbrev BasisOpen (G : Type) [Group G] [TopologicalSpace G] :=
  ∀ U : Set G, IsOpen U → 1 ∈ U → ∃ K : Subgroup G, K.Normal ∧
      IsOpen (K : Set G) ∧ (K : Set G) ⊆ U
def Divs (i : W →* G) (d : W →* Multiplicative ℤ) :=
  ∀ m : ℕ, 0 < m → ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧
      ∀ w : W, i w ∈ U → (m : ℤ) ∣ degree d w

lemma liftOrd (i : W →* G) (d : W →* Multiplicative ℤ) (φ : W)
    (ci : Continuous i) (ji : Function.Injective i) (di : DenseRange i)
    (hf : degree d φ = 1) (ck : IsCompact (d.ker : Set W))
    (bo : BasisOpen G) (dv : Divs i d) : FiniteLift i := by
  intro A _ _ a ha
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  let e := MonoidHom.ofInjective ji
  have c := ((ck.diff ha).image ci).isClosed
  have out : 1 ∈ (i '' ((d.ker : Set W) \ a.ker))ᶜ := by
    rintro ⟨w,⟨_,n⟩,h⟩
    exact n ((ji (h.trans (map_one i).symm)).symm ▸ a.ker.one_mem)
  obtain ⟨b,⟨cb,hb⟩,_⟩ := Conjectures.LanglandsBridges.DanusFiniteWeilExtension G A
    i.range (e φ) (d.comp e.symm.toMonoidHom) (a.comp e.symm.toMonoidHom)
    (show Dense (i.range : Set G) from di)
    (by simp; exact congrArg Multiplicative.ofAdd hf) bo
    (fun m hm => by
      obtain ⟨U,o,u,v⟩ := dv m hm
      refine ⟨U,o,u,fun w h => ?_⟩
      obtain ⟨w,rfl⟩ := e.surjective w
      simpa using! (show (m:ℤ) ∣ degree d w from v w h))
    ⟨_,c.isOpen_compl,out,fun w h hw => by
      obtain ⟨w,rfl⟩ := e.surjective w
      simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] at hw ⊢
      by_contra n
      exact h ⟨w,⟨hw,n⟩,rfl⟩⟩
  exact ⟨b,(isOpen_discrete ({1} : Set A)).preimage cb,fun w => by simpa using! hb (e w)⟩

lemma denseLarge {D : Type} (i : W →* G) (d : W →* Multiplicative ℤ) (φ : W)
    (hf : degree d φ = 1) (bo : BasisOpen G) (dv : Divs i d)
    (f : D → W) (df : DenseRange fun p => i (f p)) (pos : ∀ p, 0 < degree d (f p))
    (O : Set G) (o : IsOpen O) (ne : O.Nonempty) (N : ℕ) :
    ∃ p, i (f p) ∈ O ∧ (N:ℤ) ≤ degree d (f p) := by
  obtain ⟨p,hp⟩ := df.exists_mem_open o ne
  let a := f p
  obtain ⟨K,kn,ko,ks⟩ := bo ((i a * ·) ⁻¹' O) (o.preimage (continuous_const.mul continuous_id))
    (by simpa using hp)
  letI : K.Normal := kn
  letI : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology ko
  letI : Finite (G ⧸ K) := finite_of_compact_of_discrete
  let m := orderOf (QuotientGroup.mk' K (i φ))
  have mh : 0 < m := orderOf_pos _
  let b := a * φ ^ (m*N)
  have hb : i b ∈ O := by
    have u : i (φ^(m*N)) ∈ K := by
      rw [← QuotientGroup.eq_one_iff, map_pow]
      change QuotientGroup.mk' K ((i φ)^(m*N)) = 1
      rw [map_pow,pow_mul, show (QuotientGroup.mk' K (i φ)) ^ m = 1 from pow_orderOf_eq_one _,one_pow]
    rw [show b = _ from rfl,map_mul]
    exact ks u
  have big : (N:ℤ) ≤ degree d b := by
    have b0 := pos p
    have me := Nat.le_mul_of_pos_left N mh
    unfold b a
    rw [degree_mul,← zpow_natCast,degree_pow hf]
    omega
  let r := (degree d b).toNat + 1
  obtain ⟨U,uo,u1,us⟩ := dv r (by unfold r;omega)
  obtain ⟨q,oq,uq⟩ := df.exists_mem_open (o.inter (uo.preimage
    (continuous_const.mul continuous_id : Continuous fun x => (i b)⁻¹*x)))
    ⟨i b,hb,by simpa⟩
  have t := us (b⁻¹ * f q) (by rw [map_mul,map_inv];exact uq)
  have iv : degree d b⁻¹ = - degree d b := by simp [degree]
  rw [degree_mul,iv] at t
  refine ⟨q,oq,?_⟩
  by_contra! h
  have := Int.le_of_dvd (show 0 < degree d b - degree d (f q) by omega)
    (show (r:ℤ) ∣ degree d b - degree d (f q) by simpa only [neg_add_rev,neg_neg,sub_eq_add_neg,add_comm] using dvd_neg.mpr t)
  have := pos q
  unfold r at *
  omega


variable {n : ℕ}
lemma pairing (L : Matrix (Fin n) (Fin n) k →ₗ[k] k) (x : Matrix (Fin n) (Fin n) k) :
    L x = ∑ a, ∑ b, x a b * L (Matrix.single a b 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single x]
  have e (a b : Fin n) : Matrix.single a b (x a b) = x a b • Matrix.single a b (1:k) := by
    simp
  simp only [map_sum,e,map_smul,smul_eq_mul]

lemma finiteCheck {P : Type} (M : P → Matrix (Fin n) (Fin n) k) (a : P → ℕ)
    (T : (Fin n → kˣ) → P → Matrix (Fin n) (Fin n) k)
    (hT : ∀ z p r s, T z p r s = ((z r : k)^a p) * M p r s) :
    ∃ S : Finset P, ∀ z (L : Matrix (Fin n) (Fin n) k →ₗ[k] k),
      (∀ p ∈ S, L (T z p) = 0) → ∀ p, L (T z p) = 0 := by
  classical
  let I := Fin n ⊕ (Fin n × Fin n)
  let R := MvPolynomial I k
  let u : P → R := fun p => ∑ r, ∑ s, (MvPolynomial.X (Sum.inl r) ^ a p *
    MvPolynomial.C (M p r s)) * MvPolynomial.X (Sum.inr (r,s))
  have h : (Submodule.span R (Set.range u)).FG := IsNoetherian.noetherian _
  obtain ⟨S,sub,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp h
  choose g hg using fun a : ↥S => sub a.property
  refine ⟨Finset.univ.image g,fun z L hL p => ?_⟩
  let l : I → k := Sum.elim (fun r => (z r).val) (fun q => L (Matrix.single q.1 q.2 1))
  let j : R →+* k := MvPolynomial.eval l
  have ev (t : P) : j (u t) = L (T z t) := by
    rw [pairing]
    simp [j,u,l,hT,MvPolynomial.eval_X,MvPolynomial.eval_C,I,R]
  have le : Submodule.span R (Set.range u) ≤ RingHom.ker j := by
    rw [e]
    apply Submodule.span_le.mpr
    intro r hr
    let s : ↥S := ⟨r,hr⟩
    change j r = 0
    rw [← show u (g s) = r from hg s,ev]
    exact hL _ (Finset.mem_image_of_mem g (Finset.mem_univ s))
  rw [← ev]
  exact le (Submodule.subset_span (Set.mem_range_self p))


end WeilDensityComparison
open WeilDensityComparison
set_option maxHeartbeats 3000000 in

theorem Conjectures.LanglandsBridges.V4WeilUniformTwistedFrobeniusSpan : (by
  classical
  exact
    ∀ (l n : ℕ) [Fact l.Prime] (k : Type) [NormedField k]
      [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k]
      (W G Y : Type) [Group W] [Group G] [TopologicalSpace W] [TopologicalSpace G]
      [IsTopologicalGroup W] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
      (i : W →* G) (d : W →* Multiplicative ℤ) (φ : W) (F : Y → W),
    let M := Matrix (Fin n) (Fin n) k
    let deg := fun w => (d w).toAdd
    let fr := fun p : Y × W => p.2 * F p.1 * p.2⁻¹
    ∀ (R : W →* Mˣ),
    let twist := fun (z : Fin n → kˣ) (w : W) =>
      (fun a b : Fin n => ((z a ^ deg w : kˣ) : k) * (R w).val a b : M)
    Continuous i → Function.Injective i → DenseRange i →
    deg φ = 1 → IsOpen (d.ker : Set W) → IsCompact (d.ker : Set W) →
    (∀ U : Set G, IsOpen U → 1 ∈ U → ∃ K : Subgroup G, K.Normal ∧
      IsOpen (K : Set G) ∧ (K : Set G) ⊆ U) →
    (∀ m : ℕ, 0 < m → ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧
      ∀ w : W, i w ∈ U → (m : ℤ) ∣ deg w) →
    (∀ y : Y, 0 < deg (F y)) → DenseRange (fun p => i (fr p)) →
    (∀ a b : Fin n, Continuous (fun w => (R w).val a b)) →
    ∀ N : ℕ, ∃ S : Finset (Y × W),
      (∀ p ∈ S, (N : ℤ) ≤ deg (F p.1)) ∧
      ∀ z : Fin n → kˣ,
        Submodule.span k ((fun p => twist z (fr p)) '' (S : Set (Y × W))) =
        Submodule.span k (Set.range (twist z))) := by
  classical
  intro l n _ k _ _ _ _ W G Y _ _ _ _ _ _ _ _ i d φ F M deg fr R twist ci ji di hf ho ck bo dv pos den hc N
  have lift := liftOrd i d φ ci ji di hf ck bo dv
  have powe : PowerExtension k i d := power_extension (l := l) i di lift d ho
  have degF (p : Y × W) : degree d (fr p) = deg (F p.1) := by
    have iv : degree d p.2⁻¹ = - degree d p.2 := by simp [degree]
    unfold fr
    rw [degree_mul,degree_mul,iv]
    change _ = degree d _
    abel
  have fp (p : Y × W) : 0 < degree d (fr p) := by rw [degF];exact pos _
  let P := {p : Y × W // (N : ℤ) ≤ degree d (fr p)}
  obtain ⟨S,sk⟩ := finiteCheck (fun p : P => (R (fr p.val)).val)
    (fun p => (degree d (fr p.val)).toNat) (fun z p => twist z (fr p.val))
    (by
      intro z p a b
      change ((z a ^ degree d (fr p.val) : kˣ) : k) * _ = _
      rw [← show (↑((degree d (fr p.val)).toNat) : ℤ) = degree d (fr p.val) from
        Int.toNat_of_nonneg (fp _).le,zpow_natCast]
      simp [max_eq_left (fp p.val).le])
  refine ⟨S.image Subtype.val,?_,fun z => le_antisymm
    (Submodule.span_mono (by rintro _ ⟨p,_,rfl⟩;exact Set.mem_range_self _)) ?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rw [← degF]
    exact q.property
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  by_contra no
  obtain ⟨L,bad,ker⟩ := Submodule.exists_le_ker_of_notMem no
  have zero := sk z L (fun p hp => (ker
    (Submodule.subset_span ⟨p.val,Finset.mem_image_of_mem _ hp,rfl⟩)))
  have ee (a b : Fin n) : Expansion i d (fun w => twist z w a b) := by
    have e := general_entries (l := l) i di lift d ho ck φ hf R hc a b
    have h : Expansion i d (fun w => (z a : k)^degree d w) := by
      simpa only [mul_one] using expansion_atom i d (z a).ne_zero (fun _ => 1) continuous_const
    simpa only [twist,deg,degree,Units.val_zpow_eq_zpow_val] using h.mul e
  have main : Expansion i d (fun w => L (twist z w)) := by
    rw [show (fun w => L (twist z w)) = (fun w => ∑ a, ∑ b, twist z w a b * L (Matrix.single a b 1)) from funext fun w => pairing L (twist z w)]
    refine expansion_sum _ (fun a => expansion_sum _ fun b => ?_)
    exact (ee a b).mul (expansion_const _)
  apply bad
  refine main.vanish powe (fun O o hn m => ?_) w
  obtain ⟨p,v,r⟩ := denseLarge i d φ hf bo dv fr den fp O o hn (max N m)
  rw [Nat.cast_max,max_le_iff] at r
  exact ⟨fr p,v,r.2,zero ⟨p,r.1⟩⟩
