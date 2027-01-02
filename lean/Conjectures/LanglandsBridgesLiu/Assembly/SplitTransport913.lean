import Conjectures.LanglandsBridgesLiu.Assembly.Split913
import Conjectures.LanglandsBridges.Assembly.LiuV4.TargetPull

namespace LiuGlobalTransfer
set_option maxHeartbeats 42000000
set_option maxRecDepth 40000
set_option synthInstance.maxHeartbeats 270000

def SplitChart913 : Prop := (by
  classical
  exact
    ∀ (p n : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F],
    let I := Fin n
    let M := fun R : Type => Matrix I I R
    let Z := Bool × I × I
    let coord := fun {R : Type} [Field R] (a b : M R) (i : Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    ∀ (v : ValuationSubring F) [IsDiscreteValuationRing v] (V : ValuationSubring B),
    V.comap (algebraMap F B) = v →
    let E := V.valuation.Completion
    let A := v.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let R := (Valued.v (R := A)).valuationSubring
    let inc := fun x : B => (↑(WithVal.toVal V.valuation x) : E)
    let desc := fun a : M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g : Γ, ∀ i j, a i j=g (a i j)
    let loc := closure {a : M E | ∃ b, desc b ∧ ∀ i j, a i j=inc (b i j)}
    let base := closure (Set.range fun x : F => inc (algebraMap F B x))
    ∀ (S : Set (MvPolynomial Z ℤ)) (H : Subgroup (M A)ˣ),
    let eqs := fun {T : Type} [Field T] (g : (M T)ˣ) =>
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom T) (coord g.val g.inv) f = 0
    (∀ g, g ∈ H ↔ eqs g) →
    ∃ (i : A →+* E) (D : Subgroup (M E)ˣ) (e : D ≃ₜ* H),
      (∀ x : F, i (↑(WithVal.toVal v.valuation x) : A) = inc (algebraMap F B x)) ∧
      Set.range i = base ∧
      (∀ x, i x ∈ O ↔ x ∈ R) ∧
      (∀ g, g ∈ D ↔ eqs g ∧ g.val ∈ loc) ∧
      (∀ x : D, ∀ a b, x.val.val a b = i ((e x).val.val a b)))

private theorem base913 {F : Type} [Field F] {x : AlgebraicClosure F} (hs : IsSeparable F x)
    (hf : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, x = g x) :
    ∃ y : F, algebraMap F (AlgebraicClosure F) y = x := by
  let D := separableClosure F (AlgebraicClosure F)
  let u : D := ⟨x, mem_separableClosure_iff.mpr hs⟩
  have hu : u ∈ Set.range (algebraMap F D) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=F) u).mpr
    intro a
    obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) a
    exact Subtype.ext ((AlgEquiv.restrictNormal_apply D g u).trans (hf g).symm)
  obtain ⟨y,hy⟩ := hu
  exact ⟨y,congrArg Subtype.val hy⟩

private theorem unif913 {A E : Type} [Field A] [Field E] (i : A →+* E)
    (O : ValuationSubring E) (R : ValuationSubring A) (h : ∀ x, i x ∈ O ↔ x ∈ R)
    (B : Set E) (hb : Set.range i = B) (t : A) :
    (i t ∈ B ∧ i t ≠ 0 ∧ (∀ x ∈ B,
      (x ∈ O ∧ (x = 0 ∨ x⁻¹ ∉ O)) ↔ ∃ y ∈ B, y ∈ O ∧ x = i t*y)) ↔
      (t ≠ 0 ∧ (∀ x : A, (x ∈ R ∧ (x = 0 ∨ x⁻¹ ∉ R)) ↔ ∃ y ∈ R, x = t*y)) := by
  subst B
  simp only [Set.mem_range_self, true_and, ne_eq, map_eq_zero, Set.forall_mem_range,
    Set.exists_range_iff, h, ← map_inv₀, ← map_mul, i.injective.eq_iff]

open Form

theorem splitTransport913 (charts : SplitChart913) (s : Split913) : Trivial913 := by
  classical
  unfold Trivial913
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L ρ V σ τ E O inc desc loc act C eqs U stable deg pos fix simple
    hpl hn eq gm lm reg op hC fx equiv pinL pinG coc cont coeff red elliptic hv fin
  have asig : ∀ (g : Γ) (i : I), σ g i = i := by
    intro g i
    rw [show σ g = 1 from hC g]
    rfl
  have actId : ∀ g a, act g a = a := by
    intro g a
    ext i j
    simp only [act, (equiv g⁻¹).1.mp (hC _), Matrix.of_apply, Equiv.Perm.one_apply]
  have hcoc : ∀ g∈W, ∀ a∈W, ρ (g*a) = ρ g * ρ a := by
    intro g hg a ha
    apply Subtype.ext
    apply Units.ext
    exact (coc g hg a ha).trans (by rw [actId];rfl)
  let U₀ := {v : P | ∀ g ∈ (V v).inertiaSubgroup F, ρ g.val = 1}
  have Ueq : U = U₀ := Set.ext fun v =>
    ⟨fun hv g hg => (hv g hg).2,fun hv g hg => ⟨hC _,hv g hg⟩⟩
  have hred : ∀ Y : Submodule k (I → k),
      (∀ g ∈ W, ∀ x ∈ Y, (ρ g).val.val.mulVec x ∈ Y) →
      ∃ Y' : Submodule k (I → k), (∀ g ∈ W, ∀ x ∈ Y', (ρ g).val.val.mulVec x ∈ Y') ∧ IsCompl Y Y' := by
    intro Y hy
    obtain ⟨Z,hz,cp⟩ := red Y (fun g hg _ => hy g hg)
    exact ⟨Z,fun g hg => hz g hg (hC g),cp⟩
  obtain ⟨H,K,mem,cut,f,N,ns,fn,nt,ratf,level,lc,adm,cusp,spec⟩ :=
    s p l n r F k ι S w u D h G L ρ V hpl hn eq gm lm reg hcoc cont coeff hred hv (by rw [Ueq] at fin; exact fin)
  have chart (v : P) := by
    letI := v.property
    exact charts p n F v.val (V v) (hv v) S (H v) (mem v)
  choose i D' e hi range integ model' co using chart
  let K' := fun v => (K v).comap (e v).toMulEquiv.toMonoidHom
  obtain ⟨W',hW⟩ := productEquiv P (fun v => ↥(D' v)) (fun v => ↥(H v)) K' K e
    (Filter.Eventually.of_forall fun _ _ => Iff.rfl)
  let rat := fun x : Restricted (fun v => ↥(D' v)) K' =>
    ∃ y, desc y ∧ ∀ v a b, (x v).val.val a b = inc v (y a b)
  let rat₀ := fun x : Restricted (fun v => ↥(H v)) K => ∀ a b, ∃ y : F, ∀ v,
    (x v).val.val a b = (↑(WithVal.toVal v.val.valuation y) : v.val.valuation.Completion)
  have ratEq : ∀ x, rat x ↔ rat₀ (W' x) := by
    intro x
    constructor
    · rintro ⟨y,⟨sep,fixed⟩,hy⟩ a b
      obtain ⟨z,hz⟩ := base913 (sep a b) (fun g => by simpa only [asig] using fixed g a b)
      refine ⟨z,fun v => (i v).injective ?_⟩
      rw [hW,← co,hy,hi,hz]
    · intro hx
      choose y hy using hx
      refine ⟨Matrix.of fun a b => algebraMap F B (y a b),⟨fun a b => ?_,?_⟩,?_⟩
      · exact isSeparable_algebraMap (K:=B) (y a b)
      · intro g a b
        simp only [asig,Matrix.of_apply]
        exact (g.commutes _).symm
      intro v a b
      rw [co,← hW,hy,hi]
      rfl
  obtain ⟨_,g,M',_,_,_,⟨ss,gn,mt,rg,lg,adg⟩,bot,inv,van,sph⟩ :=
    pull K' K e W' hW rat rat₀ ratEq f N ⟨ns,fn,nt,ratf,lc,adm⟩
  refine ⟨D',K',?_,?_,g,M',ss,gn,mt,rg,(inv U).mpr ?_,lg,adg,?_,?_⟩
  · intro v x
    simpa only [loc,desc,asig] using model' v x
  · intro v x
    have ci (a b : I) : x.val.inv a b = i v ((e v x).val.inv a b) := by
      have hh := co v x⁻¹ a b
      rw [map_inv] at hh
      exact hh
    change e v x ∈ K v ↔ _
    simp only [cut,co,ci]
    exact forall_congr' fun a => forall_congr' fun b => and_congr (integ v _).symm (integ v _).symm
  · rw [Ueq]
    exact level
  · intro hel
    obtain ⟨R,hR⟩ := hel
    obtain ⟨n0,hc⟩ := cusp ⟨R,fun b hb => by
      obtain ⟨a,ha,cen,_⟩ := hR b (fun w hw => by
        rw [actId]
        exact congrArg (fun x : L => x.val.val) (hb w hw).eq)
      exact ⟨a,ha,cen⟩⟩
    refine ⟨bot.mpr n0,?_⟩
    intro b _ db
    let rad := fun x : Restricted (fun v => ↥(H v)) K => ∀ v a j, deg b a ≤ deg b j →
      (x v).val.val a j = (1 : M v.val.valuation.Completion) a j
    have hvn := (van rad).mpr (hc b db)
    have he : rad ∘ W' = (fun x => ∀ v a j, deg b a ≤ deg b j →
      (x v).val.val a j = (1 : M (E v)) a j) := by
      funext x
      apply propext
      simp only [Function.comp_apply,rad,hW,co]
      refine forall_congr' fun v => forall_congr' fun a => forall_congr' fun j => imp_congr_right fun _ => ?_
      rw [Matrix.one_apply,Matrix.one_apply]
      by_cases eq : a = j
      · rw [ite_eq_left eq, ite_eq_left eq]
        exact (map_eq_one_iff (i v) (i v).injective).symm
      · rw [ite_eq_right eq, ite_eq_right eq]
        exact (map_eq_zero (i v)).symm
    rw [he] at hvn
    exact hvn
  intro v uv fr base unif
  have specv := spec v (show v ∈ U₀ from Ueq ▸ uv)
  obtain ⟨exg,⟨t,ht⟩,hg⟩ := specv
  have hu := unif913 (i v) (O v) (Valued.v (R := v.val.valuation.Completion)).valuationSubring
    (integ v) base (range v)
  refine ⟨exg,⟨i v t,(hu t).mpr ht⟩,?_⟩
  intro a ha
  obtain ⟨aw,ra⟩ := hg a ha
  refine ⟨aw,?_⟩
  intro X' hx upper
  obtain ⟨x,rfl⟩ := (show X' ∈ Set.range (i v) from by rw [range];exact hx.1)
  obtain ⟨iwa,z,φ,⟨b,d,nd,cm,de⟩,values,eigen⟩ := ra x ((hu x).mp hx)
  let upper₀ := fun (b : H v) (q : X) => ∀ a j, deg h a ≤ deg h j →
    b.val.val a j = if a = j then x ^ deg q a else 0
  have ueq (b : D' v) (q : X) : upper b q ↔ upper₀ (e v b) q := by
    unfold upper upper₀
    refine forall_congr' fun a => forall_congr' fun j => imp_congr_right fun _ => ?_
    rw [co]
    split <;> simp [← map_zpow₀,(i v).injective.eq_iff]
  refine ⟨?_,z,φ ∘ e v,⟨b,d,?_⟩,?_,?_⟩
  · intro y
    obtain ⟨b,q,hb,c,hc,eqc⟩ := iwa (e v y)
    refine ⟨(e v).symm b,q,(ueq _ _).mpr (by rw [(e v).apply_symm_apply];exact hb),
      (e v).symm c,?_,(e v).injective ?_⟩
    · change e v ((e v).symm c) ∈ K v
      rw [(e v).apply_symm_apply]
      exact hc
    rw [map_mul,(e v).apply_symm_apply,(e v).apply_symm_apply]
    exact eqc
  · simp only [actId]
    exact ⟨nd,cm.eq,de⟩
  · intro b q hb c hc
    rw [Function.comp_apply,map_mul]
    exact values _ q ((ueq _ _).mp hb) _ hc
  · have de : (fun a b : P => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq P) := Subsingleton.elim _ _
    have sp : Spherical K v (K v) f N φ := by
      unfold Spherical
      rw [de]
      exact eigen
    have sp' := (sph v φ).mpr sp
    unfold Spherical at sp'
    rw [de] at sp'
    exact sp'

#print axioms splitTransport913
end LiuGlobalTransfer
