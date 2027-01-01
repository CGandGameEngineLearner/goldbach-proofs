import Mathlib
open Filter Topology
namespace LimRep
theorem compactExists {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T]
    {D : Set T} (hD : IsCompact D) (P : Y → T → Prop)
    (h : IsClosed {x : Y × T | P x.1 x.2}) :
    IsClosed {y : Y | ∃ t ∈ D, P y t} := by
  haveI := isCompact_iff_compactSpace.mp hD
  let u : Y × D → Y × T := fun x => (x.1,x.2.val)
  have co : Continuous u := by unfold u;fun_prop
  have hc := (isClosedMap_fst_of_compactSpace (Y := D)) _ (h.preimage co)
  convert hc using 1
  ext y
  exact ⟨by rintro ⟨t,ht,hp⟩;exact ⟨(y,⟨t,ht⟩),hp,rfl⟩,by
    rintro ⟨⟨y,t⟩,h,rfl⟩;exact ⟨_,t.property,h⟩⟩

variable {Γ L : Type} [TopologicalSpace Γ] [TopologicalSpace L]
theorem limit (Y : Γ → Set L) (hY : ∀ g, IsCompact (Y g))
    (ρ : Finset Γ → Γ → L) (hρ : ∀ R g, ρ R g ∈ Y g) :
    ∃ f : Γ → L, ∀ (C : Set (Γ → L)), IsClosed C →
      (∀ᶠ R in atTop, ρ R ∈ C) → f ∈ C := by
  classical
  let u := Ultrafilter.of (atTop : Filter (Finset Γ))
  obtain ⟨f,_,hf⟩ := (isCompact_univ_pi hY).ultrafilter_le_nhds'
    (Ultrafilter.map ρ u) (show (ρ ⁻¹' Set.univ.pi Y) ∈ (u : Filter _) from
      Eventually.of_forall fun R g _ => hρ R g)
  rw [Ultrafilter.coe_map] at hf
  exact ⟨f,fun C hC hr => hC.mem_of_tendsto (show Tendsto ρ u (𝓝 f) from hf)
    (hr.filter_mono (Ultrafilter.of_le _))⟩

theorem incl (g : Γ) : ∀ᶠ R : Finset Γ in atTop, g ∈ R := by
  classical
  exact (eventually_ge_atTop {g}).mono fun _ hr => hr (Finset.mem_singleton_self _)
variable {I k : Type} [NormedField k] [Fintype I] [DecidableEq I]
  {H : Subgroup (Matrix I I k)ˣ}

theorem project : Continuous fun g : H => g.val.val :=
  Units.continuous_val.comp continuous_subtype_val

theorem cvel (g : Γ) (i j : I) : Continuous fun f : Γ → H => (f g).val.val i j :=
  (project.comp (continuous_apply g)).matrix_elem i j


theorem perm (f : I → I) :
    Continuous fun x : Matrix I I k => Matrix.of fun i j => x (f i) (f j) := by
  exact continuous_matrix fun i j => continuous_id.matrix_elem _ _

theorem jord (D : Set (H × H)) (hd : IsCompact D)
    (n : ℕ) (M : Matrix I I k) {a : Matrix I I k → Matrix I I k} (ha : Continuous a) :
    IsClosed {x : H | ∃ y z : H, (y,z) ∈ D ∧
      let s := y.val.val * M * a y.val.inv
      (z.val.val - 1)^n = 0 ∧ z.val.val*s=s*a z.val.val ∧ x.val.val=z.val.val*s} := by
  let S := fun c : H × H × H => c.2.1.val.val * M * a c.2.1.val.inv
  let Z := fun c : H × H × H => c.2.2.val.val
  let P := fun (x : H) (t : H × H) =>
    (Z (x,t)-1)^n=0 ∧ Z (x,t)*S (x,t)=S (x,t)*a (Z (x,t)) ∧ x.val.val=Z (x,t)*S (x,t)
  have ec : {x : H | ∃ y z : H, (y,z) ∈ D ∧
      let s := y.val.val * M * a y.val.inv
      (z.val.val - 1)^n = 0 ∧ z.val.val*s=s*a z.val.val ∧ x.val.val=z.val.val*s} =
      {x | ∃ t ∈ D, P x t} := by
    ext x
    exact ⟨by rintro ⟨y,z,h,u⟩; exact ⟨(y,z),h,u⟩,by rintro ⟨⟨y,z⟩,h,u⟩;exact ⟨y,z,h,u⟩⟩
  rw [ec]
  refine compactExists hd P ?_
  have ci : Continuous fun x : H => x.val.inv := by
    exact project.comp continuous_inv
  have cs : Continuous S := ((project.comp (continuous_fst.comp continuous_snd)).mul
    continuous_const).mul (ha.comp (ci.comp (continuous_fst.comp continuous_snd)))
  have cz : Continuous Z := project.comp (continuous_snd.comp continuous_snd)
  exact (isClosed_eq ((cz.sub continuous_const).pow n) continuous_const).inter
    ((isClosed_eq (cz.mul cs) (cs.mul (ha.comp cz))).inter
      (isClosed_eq (project.comp continuous_fst) (cz.mul cs)))

theorem forAll {X : Type} {Y : Sort*} [TopologicalSpace X] (p : X → Y → Prop)
    (h : ∀ y, IsClosed {x | p x y}) : IsClosed {x | ∀ y, p x y} := by
  rw [show {x | ∀ y, p x y} = ⋂ y, {x | p x y} by ext;simp]
  exact isClosed_iInter h

end LimRep
open LimRep
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4FiniteFrobeniusCompactGluing : (by
  classical
  exact
    ∀ (Γ P : Type) [Group Γ] [TopologicalSpace Γ]
      (l n r : ℕ) [Fact l.Prime] (k : Type)
      [NormedField k] [NormedAlgebra (Padic l) k]
      (B : Subalgebra (Padic l) k),
    let I := Fin n
    let J := Fin r
    let M := Matrix I I k
    ∀ (L : Subgroup Mˣ) (τ : Γ →* Equiv.Perm I)
      (W geom : Set Γ) (inertia fr : P → Set Γ)
      (u : I → J → ℤ) (z : P → Γ → J → kˣ)
      (C : Γ → Set L) (D : P → Γ → Set (L × L))
      (N : Γ → I → I → ℝ → Set Γ),
    let act := fun (g : Γ) (a : M) =>
      Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let T := fun y : J → kˣ =>
      Matrix.diagonal fun i => (∏ j, y j ^ u i j).val
    let jordan := fun (v : P) (g : Γ) (x : L) =>
      ∃ a b : L, (a,b) ∈ D v g ∧
        let s := a.val.val * T (z v g) * act g a.val.inv
        (b.val.val - 1)^n = 0 ∧
        b.val.val * s = s * act g b.val.val ∧ x.val.val = b.val.val * s
    let bounded := fun ρ : Γ → L => ∀ g, ρ g ∈ C g
    let test := fun (S : Set Γ) (ρ : Γ → L) =>
      (∀ g ∈ S ∩ W, ∀ a ∈ S ∩ W,
        (ρ (g*a)).val.val = (ρ g).val.val * act g (ρ a).val.val) ∧
      (∀ g ∈ S ∩ W, ∀ i j, (ρ g).val.val i j ∈ B) ∧
      (∀ x ∈ S ∩ geom, ∀ i j, ∀ ε : ℝ, 0 < ε →
        ∀ y ∈ S ∩ geom, y ∈ N x i j ε →
          ‖(ρ y).val.val i j - (ρ x).val.val i j‖ ≤ ε) ∧
      (∀ v, ∀ g ∈ S, g ∈ inertia v → ρ g = 1) ∧
      (∀ v, ∀ g ∈ S, g ∈ fr v → jordan v g (ρ g))
    FiniteDimensional (Padic l) B →
    (∀ g, IsCompact (C g) ∧ (C g).Nonempty) →
    (∀ v, ∀ g ∈ fr v, IsCompact (D v g)) →
    (∀ x ∈ geom, ∀ i j, ∀ ε : ℝ, 0 < ε → N x i j ε ∈ nhdsWithin x geom) →
    (∀ S : Finset Γ, ∃ ρ : Γ → L, bounded ρ ∧ test (S : Set Γ) ρ) →
    IsCompact {ρ : Γ → L | bounded ρ ∧ test Set.univ ρ} ∧
    ∃ ρ : Γ → L, bounded ρ ∧
      (∀ g ∈ W, ∀ a ∈ W,
        (ρ (g*a)).val.val = (ρ g).val.val * act g (ρ a).val.val) ∧
      (∀ i j, ContinuousOn (fun g => (ρ g).val.val i j) geom) ∧
      (∀ g ∈ W, ∀ i j, (ρ g).val.val i j ∈ B) ∧
      (∀ x ∈ geom, ∀ i j, ∀ ε : ℝ, 0 < ε →
        ∀ y ∈ geom, y ∈ N x i j ε →
          ‖(ρ y).val.val i j - (ρ x).val.val i j‖ ≤ ε) ∧
      (∀ v, ∀ g ∈ inertia v, ρ g = 1) ∧
      (∀ v, ∀ g ∈ fr v, jordan v g (ρ g))) := by
  classical
  intro Γ P gg tg l n r pl k fk nk B I J M L τ W geom inertia fr u z C D N act T jordan bounded test
    fd hc hd hn ht
  have ce (g : Γ) : Continuous fun v : Γ → L => (v g).val.val :=
    project.comp (continuous_apply g)
  have ca (g : Γ) : Continuous (act g) := perm _
  have cb : IsClosed (B : Set k) := B.toSubmodule.closed_of_finiteDimensional
  have cj (v : P) (g : Γ) (hg : g ∈ fr v) : IsClosed {y | jordan v g y} :=
    jord _ (hd v g hg) n (T (z v g)) (ca g)
  have ct (S : Set Γ) : IsClosed {f | test S f} := by
    unfold test
    simp only [Set.setOf_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    · apply forAll;intro g;apply forAll;intro hg;apply forAll;intro a;apply forAll;intro ha
      exact isClosed_eq (ce (g*a)) ((ce g).mul ((ca g).comp (ce a)))
    · apply forAll;intro g;apply forAll;intro hg;apply forAll;intro i;apply forAll;intro j
      exact cb.preimage (cvel g i j)
    · apply forAll;intro x;apply forAll;intro hx;apply forAll;intro i;apply forAll;intro j
      apply forAll;intro e;apply forAll;intro he;apply forAll;intro y;apply forAll;intro hy
      apply forAll;intro hxy
      exact isClosed_le ((cvel y i j).sub (cvel x i j)).norm continuous_const
    · apply forAll;intro v;apply forAll;intro g;apply forAll;intro hg;apply forAll;intro hg'
      exact isClosed_eq (continuous_apply g) continuous_const
    · apply forAll;intro v;apply forAll;intro g;apply forAll;intro hg;apply forAll;intro hg'
      change IsClosed ((fun p : Γ → L => p g) ⁻¹' {y : L | jordan v g y})
      exact (cj v g hg').preimage (continuous_apply g)
  have cp : IsCompact {f | bounded f} := by
    simpa [bounded,Set.pi] using isCompact_univ_pi (fun g => (hc g).1)
  refine ⟨cp.inter_right (ct _),?_⟩
  choose q b t using ht
  obtain ⟨f,hf⟩ := limit C (fun g => (hc g).1) q b
  have h (S : Finset Γ) : test S f := by
    apply hf _ (ct S)
    filter_upwards [eventually_ge_atTop S] with R hr
    obtain ⟨a,c,d,e,u⟩ := t R
    exact ⟨fun g hg x hx => a g ⟨hr hg.1,hg.2⟩ x ⟨hr hx.1,hx.2⟩,
      fun g hg => c g ⟨hr hg.1,hg.2⟩,fun x hx i j ε he y hy =>
      d x ⟨hr hx.1,hx.2⟩ i j ε he y ⟨hr hy.1,hy.2⟩,fun v g hg => e v g (hr hg),
      fun v g hg => u v g (hr hg)⟩
  have qn (x : Γ) (hx : x ∈ geom) (i j) (ε : ℝ) (he : 0 < ε) (y : Γ) (hy : y∈geom) :=
    (h {x,y}).2.2.1 x ⟨by simp,hx⟩ i j ε he y ⟨by simp,hy⟩
  refine ⟨f,hf _ cp.isClosed (Eventually.of_forall b),
    fun g hg a ha => (h {g,a}).1 g ⟨by simp,hg⟩ a ⟨by simp,ha⟩,?_,
    fun g hg => (h {g}).2.1 g ⟨by simp,hg⟩,qn,
    fun v g => (h {g}).2.2.2.1 v g (by simp),fun v g => (h {g}).2.2.2.2 v g (by simp)⟩
  intro i j x hx
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [self_mem_nhdsWithin,hn x hx i j _ (half_pos he)] with y hy hxy
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (qn x hx i j _ (half_pos he) y hy hxy) (half_lt_self he)
