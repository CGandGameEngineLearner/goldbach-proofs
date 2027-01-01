import Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization
import Conjectures.LanglandsBridges.V4RestrictedQuotientSphericalSchur
import Mathlib
import Conjectures.LanglandsBridges.V4LocalTwistedSatakeInjectivity
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution

namespace HSP
noncomputable section
open SatakeSection

/- The Haar functional argument is from the verified
Conjectures.LanglandsBridges.V4RestrictedQuotientSphericalSchur,
where sphericalFunctional is private. -/
set_option maxHeartbeats 3000000 in
theorem kFunctional {H V : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ H V) (K : Subgroup H) (x : V)
    (hK : IsCompact (K : Set H))
    (hlc : ∀ z, IsLocallyConstant fun k : K => π k.val z)
    (hx : x ≠ 0) (hxK : ∀ a∈K, π a x=x) :
    ∃ l : V →ₗ[ℂ] ℂ, l x = 1 ∧ ∀ a∈K, ∀ z, l (π a z) = l z := by
  classical
  obtain ⟨u, hu⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : MeasureTheory.Measure K := MeasureTheory.Measure.haar
  let f : V → K → ℂ := fun z k => u (π ((k⁻¹ : K) : H) z)
  have hf (z : V) : MeasureTheory.Integrable (f z) μ := by
    have h : IsLocallyConstant (f z) := ((hlc z).comp u).comp_continuous continuous_inv
    exact h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let l : V →ₗ[ℂ] ℂ :=
    { toFun := fun z => ∫ k, f z k ∂μ
      map_add' := by
        intro z w
        have hadd : f (z+w) = fun k => f z k + f w k := by
          funext k
          simp only [f, map_add]
        rw [hadd, MeasureTheory.integral_add (hf z) (hf w)]
      map_smul' := by
        intro r z
        have hsmul : f (r • z) = fun k => r * f z k := by
          funext k
          simp only [f, map_smul, smul_eq_mul]
        rw [hsmul, MeasureTheory.integral_const_mul]
        rfl }
  have hne : l x ≠ 0 := by
    have hc : f x = fun _ => 1 := by
      funext k
      change u (π _ x) = 1
      rw [hxK _ (k⁻¹).property, hu]
    change (∫ k, f x k ∂μ) ≠ 0
    rw [hc, MeasureTheory.integral_const]
    exact smul_ne_zero MeasureTheory.measureReal_univ_ne_zero one_ne_zero
  refine ⟨(l x)⁻¹ • l, inv_mul_cancel₀ hne, ?_⟩
  intro a ha z
  have hinv : f (π a z) = fun k => f z ((⟨a, ha⟩ : K)⁻¹ * k) := by
    funext k
    have hmul (g h : H) : π (g*h) z = π g (π h z) := by rw [map_mul]; rfl
    simp only [f, mul_inv_rev, inv_inv, Subgroup.coe_mul, ← hmul]
  have he : l (π a z) = l z := by
    change (∫ k, f (π a z) k ∂μ) = ∫ k, f z k ∂μ
    rw [hinv, MeasureTheory.integral_mul_left_eq_self]
  simp only [LinearMap.smul_apply, he]


variable {A H V W : Type} [Group A] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {K Q : Subgroup H} {χ : H → ℂ}

set_option maxHeartbeats 3000000 in
lemma act {G U : Type} [Group G] [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ G U) (a b : G) (x : U) : π (a*b) x = π a (π b x) := by
  rw [map_mul];rfl

omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] in
set_option maxHeartbeats 3000000 in
lemma coeff (ρ : Representation ℂ H W) (x : W) (l : W →ₗ[ℂ] ℂ)
    (hx : ∀ a∈K, ρ a x=x) (hl : ∀ a∈K, ∀ z, l (ρ a z)=l z)
    (he : ∀ b T, Reps K b T → (∑ a∈T, ρ a x) = χ b • x)
    (b : H) (S : Finset H) (hs : Reps K b S) :
    (S.card : ℂ) * l (ρ b x) = χ b * l x := by
  have hh : ∑ a∈S, l (ρ a x) = ∑ _∈S, l (ρ b x) := by
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨k, hk, t, ht, rfl⟩ := DoubleCoset.mem_doubleCoset.mp (hs.1 a ha)
    rw [act,hx t ht,act,hl k hk]
  rw [← map_sum,he _ _ hs,map_smul,smul_eq_mul,Finset.sum_const,nsmul_eq_mul] at hh
  exact hh.symm

omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] in
set_option maxHeartbeats 3000000 in
theorem crossMatch (ι : H →* A) (π : Representation ℂ A V) (ρ : Representation ℂ H W)
    (x : V) (u : W) (l : V →ₗ[ℂ] ℂ) (m : W →ₗ[ℂ] ℂ)
    (hc : Submodule.span ℂ (Set.range fun a => π a x) = ⊤)
    (hf : ∀ a : A, ∃ (b : H) (c : A), a = ι b*c ∧ ∀ k, Commute c (ι k))
    (hx : ∀ a∈K, π (ι a) x=x) (hl : ∀ a∈K, ∀ z, l (π (ι a) z)=l z)
    (hu : ∀ a∈K, ρ a u=u) (hm : ∀ a∈K, ∀ z, m (ρ a z)=m z)
    (hm' : m u = 1)
    (hex : ∀ b, ∃ T, Reps K b T)
    (he : ∀ b T, Reps K b T → (∑ a∈T, π (ι a) x) = χ b • x)
    (he' : ∀ b T, Reps K b T → (∑ a∈T, ρ a u) = χ b • u)
    (y : V) : ∃ w : W, ∀ a, l (π (ι a) y) = m (ρ a w) := by
  have hy : y ∈ Submodule.span ℂ (Set.range fun a => π a x) := hc.symm ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,rfl⟩ := hv
    obtain ⟨b,c,rfl,hc⟩ := hf a
    let l' := l.comp (π c)
    refine ⟨l' x • ρ b u,fun h => ?_⟩
    have hinv (a) (ha : a∈K) (z) : l' (π (ι a) z)=l' z := by
      change l (π c (π (ι a) z)) = l (π c z)
      rw [←act,(hc a).eq,act,hl _ ha]
    have hz : l (π (ι h) (π (ι b * c) x)) = l' (π (ι (h*b)) x) := by
      change _ = l (π c (π (ι (h*b)) x))
      rw [←act,←act,(hc _).eq,map_mul ι,mul_assoc]
    obtain ⟨S,hs⟩ := hex (h*b)
    obtain ⟨z,_⟩ := (hs.2 _ (DoubleCoset.mem_doubleCoset_self K K _)).exists
    have hn : (S.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_,z.property⟩).ne'
    have e₁ := coeff (π.comp ι) x l' hx hinv he _ S hs
    have e₂ := coeff ρ u m hu hm he' _ S hs
    rw [hz,map_smul,map_smul,smul_eq_mul,←act]
    apply mul_left_cancel₀ hn
    rw [mul_left_comm _ (l' x),e₂,hm',mul_one,mul_comm (l' x)]
    exact e₁
  | zero => exact ⟨0,by intro a;simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨v,hv⟩ := hy
    obtain ⟨w,hw⟩ := hz
    exact ⟨v+w,by intro a;simp only [map_add,hv,hw]⟩
  | smul c y _ hy =>
    obtain ⟨v,hv⟩ := hy
    exact ⟨c • v,by intro a;simp only [map_smul,hv]⟩

omit [IsTopologicalGroup H] [T2Space H] in
set_option maxHeartbeats 3000000 in
theorem fixedLift (ρ : Representation ℂ H W) (m : W →ₗ[ℂ] ℂ)
    (hq : IsCompact (Q : Set H)) (hlc : ∀ z, IsLocallyConstant fun k : Q => ρ k.val z)
    (f : H → ℂ) (hr : ∀ a q, q∈Q → f (a*q) = f a)
    (w : W) (hw : ∀ a, f a = m (ρ a w)) :
    ∃ z : W, (∀ q∈Q, ρ q z=z) ∧ ∀ a, f a = m (ρ a z) := by
  classical
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hq
  let B := (hlc w).range_finite.toFinset
  have hb (z) : z ∈ B ↔ ∃ q:Q, ρ q.val w = z := Set.Finite.mem_toFinset _
  have hn : (B.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr (show B.Nonempty from ⟨_,(hb _).mpr ⟨1,rfl⟩⟩)).ne'
  refine ⟨(B.card : ℂ)⁻¹ • ∑ z ∈ B, z,?_,?_⟩
  · intro j hj
    rw [map_smul,map_sum]
    congr 1
    refine Finset.sum_bijective (ρ j) (Representation.apply_bijective ρ j) ?_ (fun _ _ => rfl)
    intro z
    rw [hb,hb]
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨⟨j,hj⟩ * k,act _ _ _ _⟩
    · rintro ⟨k,hk⟩
      refine ⟨⟨j,hj⟩⁻¹ * k, ?_⟩
      change ρ (j⁻¹*k.val) w = z
      rw [act,hk,←act,inv_mul_cancel,map_one];rfl
  · intro a
    rw [map_smul,map_sum,map_smul,map_sum]
    have he : ∑ z∈B,m (ρ a z) = ∑ _∈B,f a := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨q,rfl⟩ := (hb _).mp hz
      rw [←act,←hw,hr _ _ q.property]
    rw [he,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hn]
open scoped Topology

set_option maxHeartbeats 3000000 in
theorem crossEq (ι : H →* A) (π : Representation ℂ A V) (ρ : Representation ℂ H W)
    (K Q : Subgroup H) (χ : H → ℂ) (x : V) (u : W)
    (hk : IsCompact (K : Set H)) (hq : IsCompact (Q : Set H))
    (hlc : ∀ z, IsLocallyConstant fun k : K => π (ι k.val) z)
    (hlc' : ∀ z, IsLocallyConstant fun k => ρ k z)
    (hcyc : ∀ y : V, y ≠ 0 → Submodule.span ℂ (Set.range fun a => π a y) = ⊤)
    (hf : ∀ a : A, ∃ (b : H) (c : A), a = ι b*c ∧ ∀ k, Commute c (ι k))
    (hx : x ≠ 0) (hxK : ∀ a∈K, π (ι a) x=x)
    (hu : u ≠ 0) (huK : ∀ a∈K, ρ a u=u)
    (he : ∀ b T, Reps K b T → (∑ a∈T, π (ι a) x) = χ b • x)
    (he' : ∀ b T, Reps K b T → (∑ a∈T, ρ a u) = χ b • u)
    (hex : ∀ b, ∃ T, Reps K b T)
    (S : Finset H) (α : ℂ) (ha : ∀ v, (∀ c∈Q, ρ c v = v) → (∑ t∈S,ρ t v) = α • v)
    (y : V) (hy : ∀ c∈Q, π (ι c) y=y) : (∑ t∈S, π (ι t) y) = α • y := by
  obtain ⟨l,hl,hl'⟩ := kFunctional (π.comp ι) K x hk hlc hx hxK
  obtain ⟨m,hm,hm'⟩ := kFunctional ρ K u hk
    (fun z => (hlc' z).comp_continuous continuous_subtype_val) hu huK
  have aux (Y : V) (hy' : ∀ c∈Q, π (ι c) Y=Y) (b : H) :
      l (π (ι b) (∑ t∈S, π (ι t) Y)) = l (π (ι b) (α • Y)) := by
    obtain ⟨w,hw⟩ := crossMatch ι π ρ x u l m (hcyc x hx) hf hxK hl' huK hm' hm hex he he' Y
    obtain ⟨z,hz,hz'⟩ := fixedLift ρ m hq (fun z => (hlc' z).comp_continuous continuous_subtype_val)
      (fun a => l (π (ι a) Y)) (fun a q hq => by rw [map_mul ι,act,hy' q hq]) w hw
    change ∀ a, l (π (ι a) Y) = m (ρ a z) at hz'
    rw [map_smul,map_sum,map_smul,map_sum,hz']
    calc
      _ = ∑ t∈S, m (ρ b (ρ t z)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [←act,←map_mul ι,hz',act]
      _ = _ := by rw [←map_sum,←map_sum,ha _ hz,map_smul,map_smul]
  by_contra hn
  have hd := hcyc _ (sub_ne_zero.mpr hn)
  have hle : Submodule.span ℂ (Set.range fun a => π a ((∑ t∈S, π (ι t) y) - α • y)) ≤
      LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,c,rfl,hc⟩ := hf a
    have heq (a : H) : π c (π (ι a) y) = π (ι a) (π c y) := by
      rw [←act,(hc a).eq,act]
    change l (π (ι b * c) ((∑ t∈S, π (ι t) y) - α • y)) = 0
    rw [act,map_sub,map_sum,map_smul,map_sub,map_sub,sub_eq_zero]
    simp only [heq]
    exact aux (π c y) (fun d hd => by rw [←heq,hy _ hd]) b
  rw [hd] at hle
  exact one_ne_zero (hl.symm.trans (LinearMap.mem_ker.mp (hle Submodule.mem_top)))

def tr (a : H) (f : H → ℂ) (x : H) := f (x*a)

def shifts (H : Type) [Group H] : Representation ℂ H (H → ℂ) where
  toFun a :=
    { toFun := tr a
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  map_one' := by
    ext f a
    change f (a*1) = f a
    rw [mul_one]
  map_mul' := by
    intro a b
    ext f x
    change f (x*(a*b)) = f ((x*a)*b)
    rw [mul_assoc]

def arena (φ : H → ℂ) := Submodule.span ℂ (Set.range fun a => tr a φ)

omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] in
set_option maxHeartbeats 3000000 in
lemma preserve (φ : H → ℂ) (a : H) : arena φ ≤ (arena φ).comap (shifts H a) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b,rfl⟩
  refine Submodule.subset_span ⟨a*b,?_⟩
  exact act (shifts H) a b φ

omit [T2Space H] in
set_option maxHeartbeats 3000000 in
lemma arenaSmooth {φ : H → ℂ} (ho : IsOpen (K : Set H)) (hφK : ∀ a, ∀ k∈K, φ (a*k)=φ a)
    {f : H → ℂ} (hf : f ∈ arena φ) : IsLocallyConstant (fun a => tr a f) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨b,rfl⟩ := hf
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    have he : ∀ᶠ x in 𝓝 a, (a*b)⁻¹ * (x*b) ∈ K :=
      (show Continuous (fun x => (a*b)⁻¹ * (x*b)) by fun_prop).continuousAt.preimage_mem_nhds
        (ho.mem_nhds (by simp))
    filter_upwards [he] with x hx
    funext t
    change φ (t*x*b) = φ (t*a*b)
    simpa only [mul_assoc, mul_inv_cancel_left] using hφK (t*(a*b)) _ hx
  | zero => exact IsLocallyConstant.const (0 : H → ℂ)
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.comp (c • ·)

omit [IsTopologicalGroup H] [T2Space H] in
set_option maxHeartbeats 3000000 in
lemma mapReps (e : H ≃ₜ* H) (hQ : ∀ x, x ∈ Q ↔ e x ∈ K)
    {b : H} {T : Finset H} (ht : Reps Q b T) :
    Reps K (e b) (T.map e.toMulEquiv.toEquiv.toEmbedding) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact (ICv.dc K Q e hQ b x).mp (ht.1 x hx)
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨z,hz,hzu⟩ := ht.2 x ((ICv.dc K Q e hQ b x).mpr hy)
    have heq (a) : a⁻¹ * x ∈ Q ↔ (e a)⁻¹ * e x ∈ K := by rw [hQ,map_mul,map_inv]
    refine ⟨⟨e z.val,Finset.mem_map.mpr ⟨_,z.property,rfl⟩⟩,(heq _).mp hz,?_⟩
    rintro ⟨v,hv⟩ hw
    obtain ⟨w,hw',rfl⟩ := Finset.mem_map.mp hv
    exact Subtype.ext (congrArg (fun a : ↥T => e a.val) (hzu ⟨w,hw'⟩ ((heq _).mpr hw)))

omit [IsTopologicalGroup H] [T2Space H] in
set_option maxHeartbeats 3000000 in
lemma repExist (e : H ≃ₜ* H) (hQ : ∀ x, x ∈ Q ↔ e x ∈ K)
    (hex : ∀ b, ∃ T, Reps K b T) (a : H) : ∃ T, Reps Q a T := by
  obtain ⟨S,hs⟩ := hex (e a)
  have h := mapReps e.symm (fun x => by simpa using (hQ (e.symm x)).symm) hs
  rw [e.symm_apply_apply] at h
  exact ⟨_,h⟩

set_option maxHeartbeats 3000000 in
theorem transfer (ι : H →* A) (π : Representation ℂ A V) (K Q : Subgroup H)
    (e : H ≃ₜ* H) (b : H) (φ χ : H → ℂ) (x : V)
    (ho : IsOpen (K : Set H)) (hk : IsCompact (K : Set H)) (hq : IsCompact (Q : Set H))
    (hlc : ∀ z, IsLocallyConstant fun k : K => π (ι k.val) z)
    (hcyc : ∀ y : V, y ≠ 0 → Submodule.span ℂ (Set.range fun a => π a y) = ⊤)
    (hf : ∀ a : A, ∃ (b : H) (c : A), a = ι b*c ∧ ∀ k, Commute c (ι k))
    (hx : x ≠ 0) (hxK : ∀ a∈K, π (ι a) x=x)
    (he : ∀ b T, Reps K b T → (∑ a∈T, π (ι a) x) = χ b • x)
    (hex : ∀ b, ∃ T, Reps K b T)
    (hφ : φ 1 = 1) (hφK : ∀ a, ∀ k∈K, φ (a*k)=φ a)
    (hφe : ∀ b T, Reps K b T → ∀ a, (∑ y∈T, φ (a*y)) = χ b * φ a)
    (hQ : ∀ x, x ∈ Q ↔ e x ∈ K)
    (hsec : ∀ f∈Submodule.span ℂ (Set.range fun a => tr a φ),
       (∀ c∈Q, tr c f=f) → ∃ z : ℂ, ∀ h, f h=z * φ (b * e h)) :
    ∀ a T, Reps Q a T → ∀ y, (∀ c∈Q, π (ι c) y=y) →
      (∑ t∈T, π (ι t) y) = χ (e a) • y := by
  let W := arena φ
  let ρ : Representation ℂ H W := (shifts H).subrepresentation W (preserve φ)
  let u : W := ⟨φ, Submodule.subset_span ⟨1,by funext t;exact congrArg φ (mul_one _)⟩⟩
  have hρ (a : H) (z : W) : (ρ a z).val = tr a z.val := rfl
  have hu : u ≠ 0 := by
    intro h
    have h' : φ 1 = 0 := congrArg (fun t : W => t.val 1) h
    exact one_ne_zero (hφ.symm.trans h')
  have huK (c) (hc : c∈K) : ρ c u=u :=
    Subtype.ext (funext fun a => hφK a c hc)
  have he' (a : H) (T : Finset H) (ht : Reps K a T) : (∑ t∈T, ρ t u) = χ a • u := by
    apply Subtype.ext
    change W.subtype (∑ t∈T, ρ t u) = W.subtype (χ a • u)
    rw [map_sum,map_smul]
    funext x
    rw [Finset.sum_apply]
    exact hφe a T ht x
  have smooth (z : W) : IsLocallyConstant (fun a => ρ a z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    filter_upwards [(arenaSmooth ho hφK z.property).eventually_eq a] with c hc
    exact Subtype.ext hc
  intro a T ht
  apply crossEq ι π ρ K Q χ x u hk hq hlc smooth hcyc hf hx hxK hu huK he he' hex T (χ (e a))
  intro f hf'
  obtain ⟨z,hz⟩ := hsec f.val f.property (fun c hc => congrArg Subtype.val (hf' c hc))
  have heq (h) := hφe _ _ (mapReps e hQ ht) (b * e h)
  apply Subtype.ext
  change W.subtype (∑ t∈T, ρ t f) = W.subtype (χ (e a) • f)
  rw [map_sum,map_smul]
  funext h
  rw [Finset.sum_apply]
  change ∑ t∈T, f.val (h*t) = χ (e a) * f.val h
  have hh : ∑ t∈T, φ (b * e h * e t) = χ (e a) * φ (b * e h) := by
    have h₀ := heq h
    rw [Finset.sum_map] at h₀
    exact h₀
  simp only [hz,map_mul,←mul_assoc b,←Finset.mul_sum,hh]
  ring

end
end HSP

namespace HSP
open SatakeSection
noncomputable section
variable {E k : Type} [Field E] [TopologicalSpace E] [Field k]
   {n r : ℕ} {H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ} {K Q : Subgroup H}
   {t : E} {w : Fin n → Fin r → ℤ} {h : Fin r → ℤ}

set_option maxHeartbeats 3000000 in
theorem hsec (ι : k ≃+* ℂ) (z : Fin r → kˣ) {q : ℂ} (hq : q ≠ 0)
    (P : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (ht : t ≠ 0)
    (iw : ∀ x : H, ∃ b e, Upper t w h b e ∧ ∃ a ∈ K, x = b*a)
    (φ : H → ℂ)
    (hφ : ∀ b e, Upper t w h b e → ∀ a ∈ K, φ (b*a) = weight ι z q P e)
    (α : H ≃ₜ* H) (hQ : ∀ x, x ∈ Q ↔ α x ∈ K)
    (y : H) (hy : ∀ x e, Upper t w h x e → Upper t w h (y * α.symm x * y⁻¹) e) :
    ∀ f∈Submodule.span ℂ (Set.range fun a => tr a φ),
       (∀ c∈Q, tr c f=f) → ∃ z : ℂ, ∀ b, f b=z * φ (α y⁻¹ * α b) := by
  have law {x : H} {e : Fin r → ℤ} (hx : Upper t w h x e) (a : H) :
      φ (x*a) = weight ι z q P e * φ a := by
    obtain ⟨b,d,hb,c,hc,rfl⟩ := iw a
    rw [←mul_assoc,hφ _ _ (upper_mul ht hx hb) _ hc,hφ _ _ hb _ hc,weight_add ι z hq]
  intro f hf hfix
  have law' {x : H} {e : Fin r → ℤ} (hx : Upper t w h x e) (a : H) :
      f (x*a) = weight ι z q P e * f a := by
    clear hfix
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨b,rfl⟩ := hg
      change φ (x*a*b) = weight ι z q P e * φ (a*b)
      rw [mul_assoc,law hx]
    | zero => simp
    | add g j _ _ hg hj => simp only [Pi.add_apply,hg,hj,mul_add]
    | smul c g _ hg => simp only [Pi.smul_apply,smul_eq_mul,hg,mul_left_comm c]
  refine ⟨f y,fun b => ?_⟩
  obtain ⟨x,e,hx,a,ha,he⟩ := iw (α y⁻¹*α b)
  have eq : b = (y*α.symm x*y⁻¹)*y*α.symm a := by
    apply α.injective
    rw [map_mul,map_mul,map_mul,map_mul,α.apply_symm_apply,α.apply_symm_apply,
      map_inv,mul_assoc _ (α y)⁻¹,inv_mul_cancel,mul_one,mul_assoc,←he,map_inv,mul_inv_cancel_left]
  have hq' : α.symm a ∈ Q := (hQ _).mpr (by rwa [α.apply_symm_apply])
  have hf' (x) : f (x * α.symm a) = f x :=
    congrFun (hfix _ hq') x
  rw [he,hφ _ _ hx _ ha,eq,hf',law' (hy _ _ hx),mul_comm]

end
end HSP

-- The restricted-product and quotient arguments below adapt the published
-- V4RestrictedQuotientSphericalSchur to an arbitrary local chart.
namespace SatChart
open RestrictedProduct Filter

set_option maxHeartbeats 3000000 in
lemma single_cont (P : Type) [DecidableEq P] (H : P → Type) [∀ i, Group (H i)]
    [∀ i, TopologicalSpace (H i)] (K : ∀ i, Subgroup (H i)) (v : P) :
    Continuous (mulSingleMonoidHom K v) := by
  let T := {i : P | i ≠ v}
  let g : H v → RestrictedProduct H (fun i => (K i : Set (H i))) (principal T) :=
    fun x => ⟨fun i => mulSingle K v x i, eventually_principal.mpr fun i hi => by
      change mulSingle K v x i ∈ K i
      rw [mulSingle_eq_of_ne K x (show i≠v from hi)];exact (K i).one_mem⟩
  have hg : Continuous g := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    apply continuous_pi
    intro i
    change Continuous fun x => mulSingle K v x i
    by_cases hi : i=v
    · subst i;simp only [mulSingle_eq_same];exact continuous_id
    simp only [mulSingle_eq_of_ne K _ hi]
    exact continuous_const
  have hT : cofinite ≤ principal T := le_principal_iff.mpr (eventually_cofinite_ne v)
  exact (RestrictedProduct.continuous_inclusion hT).comp hg

set_option maxHeartbeats 3000000 in
lemma chartLevel (P : Type) [DecidableEq P] (H : P → Type) [∀ i, Group (H i)]
    [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    (K : ∀ i, Subgroup (H i)) (v : P) (e : H v ≃ₜ* H v)
    (hk : ∀ i, IsOpen (K i : Set (H i)) ∧ IsCompact (K i : Set (H i))) :
    let A := RestrictedProduct H (fun i => (K i : Set (H i))) Filter.cofinite
    let ι : H v →* A := (RestrictedProduct.mulSingleMonoidHom K v).comp e.symm.toMulEquiv.toMonoidHom
    Continuous (fun k : K v => ι k.val) ∧
    (∀ g : A, ∃ (h : H v) (c : A), g = ι h * c ∧ ∀ k, Commute c (ι k)) ∧
    ∃ B : Subgroup A, IsOpen (B : Set A) ∧ IsCompact (B : Set A) ∧
    ∀ g ∈ B, ∃ h ∈ K v, ∃ c : A, g = ι h * c ∧ ∀ k, Commute c (ι k) := by
  intro A ι
  let : Fact (∀ i, IsOpen (K i : Set (H i))) := ⟨fun i => (hk i).1⟩
  have split (g:A) : ∃ c:A, g=ι (e (g v))*c ∧ ∀ k, Commute c (ι k) := by
    refine ⟨(ι (e (g v)))⁻¹ * g, (mul_inv_cancel_left _ _).symm, ?_⟩
    intro k
    change _ * _ = _ * _
    ext i
    change ((ι (e (g v)) i)⁻¹ * g i) * (ι k i) = (ι k i) * ((ι (e (g v)) i)⁻¹ * g i)
    by_cases h : i=v
    · subst i
      have he (t : H v) : ι t v = e.symm t := RestrictedProduct.mulSingle_eq_same K v _
      rw [he,e.symm_apply_apply,inv_mul_cancel,one_mul,mul_one]
    have he (t : H v) : ι t i = 1 := RestrictedProduct.mulSingle_eq_of_ne K _ h
    rw [he k,mul_one,one_mul]
  obtain ⟨_,_,D,hdo,hdc,_⟩ := RestrictedSchur.level P H K v hk
  refine ⟨(single_cont P H K v).comp (e.symm.continuous.comp continuous_subtype_val),
    fun g=> ⟨_,split g⟩,?_⟩
  let ev : A →* H v := RestrictedProduct.evalMonoidHom H v
  let B := (K v).comap (e.toMulEquiv.toMonoidHom.comp ev)
  have ho : IsOpen (B : Set A) := (hk v).1.preimage
    (e.continuous.comp (RestrictedProduct.continuous_eval v))
  exact ⟨D ⊓ B,hdo.inter ho,hdc.inter_right (B.isClosed_of_isOpen ho),
    fun g hg => ⟨_,hg.2,split g⟩⟩


open SatakeSection
open scoped Classical

set_option maxHeartbeats 3000000 in
lemma compactQ {H : Type} [Group H] [TopologicalSpace H] {Q K : Subgroup H}
    {e : H ≃ₜ* H} (he : ∀ a, a∈Q ↔ e a∈K) (hk : IsCompact (K : Set H)) :
    IsCompact (Q : Set H) := by
  have h : (Q : Set H) = e.symm '' (K : Set H) := by
    ext a
    constructor
    · intro ha
      exact ⟨e a,(he a).mp ha,e.symm_apply_apply _⟩
    rintro ⟨y,hy,rfl⟩
    exact (he _).mpr (by rw [e.apply_symm_apply];exact hy)
  rw [h]
  exact hk.image e.symm.continuous

set_option maxHeartbeats 3000000 in
theorem allSchur : (by
  classical
  exact
    ∀ (P : Type) [DecidableEq P] (H : P → Type) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
      (K : ∀ i, Subgroup (H i)) (v : P),
    (∀ i, IsOpen (K i : Set (H i)) ∧ IsCompact (K i : Set (H i))) →
    let A := RestrictedProduct H (fun i => (K i : Set (H i))) Filter.cofinite
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    ∀ (f : A → ℂ) (N : Submodule ℂ (A → ℂ)),
    let R := fun (a : H v) => tr (RestrictedProduct.mulSingle K v a)
    let fixed := fun (Q : Subgroup (H v)) (y : A → ℂ) => ∀ b∈Q, R b y - y ∈ N
    let eig := fun (Q : Subgroup (H v)) (ψ : H v → ℂ) =>
      ∀ b S, Reps Q b S → ∀ y∈span f, fixed Q y →
        (∑ a∈S, R a y) - ψ b • y∈N
    N ≤ span f → f∉N → (∀ g∈N, ∀ a, tr a g∈N) →
    (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧
      (g∉N → span g ⊔ N = span f)) →
    (∀ J : Subgroup A, IsOpen (J : Set A) → ∃ Y : Submodule ℂ (A → ℂ),
      FiniteDimensional ℂ Y ∧ ∀ g∈span f, (∀ j∈J, tr j g=g) → g∈Y) →
    ∀ (Inner : (H v ≃ₜ* H v) → Prop) (T : (H v → ℂ) → Prop),
    let chart := fun (Q:Subgroup (H v)) (e:H v ≃ₜ* H v) =>
      Inner e ∧ (∀ x, x∈Q ↔ e x∈K v) ∧ ∃ y∈span f, y∉N ∧ fixed Q y
    let good := fun (d:H v→ℕ) (χ:H v→ℂ) =>
      (∀ b S, Reps (K v) b S → d b = S.card) ∧
      χ 1 = 1 ∧
      (∀ b, ∀ a∈K v, ∀ c∈K v, χ (a*b*c) = χ b) ∧
      (∀ a b S R, Reps (K v) a S → Reps (K v) b R →
        (∑ x∈S, ∑ y∈R, χ (x*y) / (d (x*y) : ℂ)) = χ a * χ b)
    (∀ e₀ e₁, Inner e₀ → Inner e₁ → Inner (e₀.symm.trans e₁)) →
    (∃ Q e, chart Q e) →
    (∀ b : H v, ∃ S, Reps (K v) b S) →
    (∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (π : Representation ℂ (H v) Y),
      let inv := fun y : Y => ∀ a∈K v, π a y=y
      let op := fun (S : Finset (H v)) (y : Y) => ∑ a∈S, π a y
      ∀ y, inv y → ∀ a b S T, Reps (K v) a S → Reps (K v) b T →
        inv (op S y) ∧ op S (op T y) = op T (op S y)) →
    (∀ d χ, good d χ → ∃ φ, T φ ∧ φ 1 = 1 ∧ (∀ a, ∀ k∈K v, φ (a*k)=φ a) ∧
      ∀ b S, Reps (K v) b S → ∀ a, (∑ y∈S, φ (a*y)) = χ b * φ a) →
    (∀ α, Inner α → ∀ φ, T φ → ∃ b, ∀ g∈Submodule.span ℂ (Set.range fun a => HSP.tr a φ),
       (∀ c, α c ∈ K v → HSP.tr c g=g) → ∃ z : ℂ, ∀ h, g h=z * φ (b * α h)) →
    ∃ (d : H v → ℕ) (χ : H v → ℂ), good d χ ∧
      ∀ Q e, chart Q e → (∀ b,∃ S,Reps Q b S) ∧ ∀ ψ, (eig Q ψ ↔ ∀ b, ψ b=χ (e b))) := by
  classical
  intro P _ H _ _ _ _ K v hk A tr span f N R fixed eig hN _ hn hsp hadm
    Inner T chart good hinner hne hrep hcomm hSat hsec
  obtain ⟨Q₀,e,hie,he,g,hg,hgn,hgf⟩ := hne
  let : Fact (∀ i, IsOpen (K i : Set (H i))) := ⟨fun i => (hk i).1⟩
  let U := span f
  let ι : H v →* A := (RestrictedProduct.mulSingleMonoidHom K v).comp e.symm.toMulEquiv.toMonoidHom
  let σ : Representation ℂ A (A → ℂ) :=
    { toFun := fun a =>
        { toFun := tr a
          map_add' := by intro _ _; rfl
          map_smul' := by intro _ _; rfl }
      map_one' := by
        ext g x
        change g (x*1) = g x
        rw [mul_one]
      map_mul' := by
        intro a b
        ext g x
        change g (x*(a*b)) = g ((x*a)*b)
        rw [mul_assoc] }
  have stable : ∀ a, U ≤ U.comap (σ a) := by
    intro a
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    change σ a (tr b f) ∈ U
    have he : σ a (tr b f) = tr (a*b) f := by
      funext x
      change f ((x*a)*b) = f (x*(a*b))
      rw [mul_assoc]
    rw [he]
    exact Submodule.subset_span ⟨a*b,rfl⟩
  let ρ := σ.subrepresentation U stable
  let W := N.comap U.subtype
  have hw : ∀ a, W ≤ W.comap (ρ a) := fun a g hg => hn g.val hg a
  let V := ↥U ⧸ W
  let π : Representation ℂ A V := ρ.quotient W hw
  let q : U →ₗ[ℂ] V := W.mkQ
  have inter : ∀ a u, q (ρ a u) = π a (q u) := fun _ _ => rfl
  have zero : ∀ u : U, q u = 0 ↔ u.val ∈ N := fun _ => Submodule.Quotient.mk_eq_zero W
  have lc : ∀ u : U, IsLocallyConstant fun a => ρ a u := by
    intro u
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro z
    have he : {a | ρ a u = z} = {a | tr a u.val = z.val} := by
      ext a
      exact Subtype.ext_iff
    change IsOpen {a | ρ a u = z}
    rw [he]
    exact (hsp _ u.property).1.isOpen_fiber _
  have lcV : ∀ z : V, IsLocallyConstant fun a => π a z := by
    intro z
    obtain ⟨u,rfl⟩ := W.mkQ_surjective z
    exact (lc u).comp q
  have adm : ∀ J : Subgroup A, IsOpen (J : Set A) → ∃ Y : Submodule ℂ U,
      FiniteDimensional ℂ Y ∧ ∀ x, (∀ j∈J, ρ j x=x) → x∈Y := by
    intro J ho
    obtain ⟨Y,hY,hy⟩ := hadm J ho
    let Z := Y.comap U.subtype
    let e : Z →ₗ[ℂ] Y := (U.subtype.comp Z.subtype).codRestrict Y (fun z => z.property)
    have ei : Function.Injective e := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : Y => t.val) h))
    exact ⟨Z, Module.Finite.of_injective e ei, fun u hu =>
      hy u.val u.property fun j hj => congrArg Subtype.val (hu j hj)⟩
  have cyclic : ∀ z : V, z ≠ 0 → Submodule.span ℂ (Set.range fun a => π a z) = ⊤ := by
    intro z hz
    obtain ⟨u,hu⟩ := W.mkQ_surjective z
    change q u = z at hu
    subst z
    have hnot : u.val ∉ N := fun h => hz ((zero u).mpr h)
    have hu' := (hsp u.val u.property).2 hnot
    let L := Submodule.span ℂ (Set.range fun a => π a (q u))
    let Z := (L.comap q).map U.subtype
    have hle : span u.val ⊔ N ≤ Z := by
      refine sup_le (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨a,rfl⟩
        exact ⟨ρ a u, Submodule.subset_span ⟨a,rfl⟩, rfl⟩
      · intro g hg
        refine ⟨⟨g,hN hg⟩,?_,rfl⟩
        change q (⟨g,hN hg⟩ : U) ∈ L
        rw [(zero _).mpr hg]
        exact L.zero_mem
    rw [hu'] at hle
    apply top_unique
    intro t _
    obtain ⟨b,rfl⟩ := W.mkQ_surjective t
    obtain ⟨c,hc,he⟩ := hle b.property
    have hcb : c = b := Subtype.ext he
    subst c
    exact hc
  have fixq : ∀ u : U, fixed Q₀ u.val → ∀ a∈K v, π (ι a) (q u) = q u := by
    intro u hu a ha
    rw [← inter, ← sub_eq_zero, ← map_sub, zero]
    exact hu (e.symm a) ((he _).mpr (by rwa [e.apply_symm_apply]))
  obtain ⟨hi,hfac,B,hbo,hbc,hbf⟩ := chartLevel P H K v e hk
  let y : V := q ⟨g,hg⟩
  have yn : y ≠ 0 := fun he => hgn ((zero _).mp he)
  have yf := fixq ⟨g,hg⟩ hgf
  obtain ⟨J,hjo,hjc,hj⟩ := levelFixed A (H v) V π ι (K v) y (lcV y) yf B hbo hbc hbf
  obtain ⟨Y,hY,hYm⟩ := RestrictedSchur.admLift A U V ρ π q W.mkQ_surjective inter lc adm J hjo hjc
  have hrep0 := hrep
  choose S hS using hrep0
  let τ : Representation ℂ (H v) V := π.comp ι
  obtain ⟨x,hx,xf,χ,he⟩ := commonEigen (H v) V τ (K v) S y Y hY yn yf
    (fun z hz hzf => hYm z (hj z hz hzf))
    (fun z hz a b => hcomm V τ z hz a b _ _ (hS a) (hS b))
  have hlc : ∀ z, IsLocallyConstant fun k : K v => π (ι k.val) z :=
    fun z => (lcV z).comp_continuous hi
  obtain ⟨d,hd,h1,hinv,hprod,hχ⟩ := sphericalVals (H v) V τ (K v) S x χ
    (hk v).2 hlc hx xf he hS
  have hgood : good d χ := ⟨hd,h1,hinv,hprod⟩
  obtain ⟨φ,hT,hφ,hφK,hφe⟩ := hSat d χ hgood
  refine ⟨d,χ,hgood,?_⟩
  rintro Q e' ⟨hie',he',y',hy',hyn',hyf'⟩
  have hex := HSP.repExist e' he' hrep
  refine ⟨hex,?_⟩
  let α := e.symm.trans e'
  let Q' := (K v).comap α.toMulEquiv.toMonoidHom
  have hQ : ∀ t, t∈Q' ↔ α t∈K v := fun _ => Iff.rfl
  have hQ' (c : H v) : c∈Q ↔ e c∈Q' := by
    rw [hQ,he']
    change _ ↔ e' (e.symm (e c)) ∈ _
    rw [e.symm_apply_apply]
  obtain ⟨b,hb⟩ := hsec α (hinner _ _ hie hie') φ hT
  have ht := HSP.transfer ι π (K v) Q' α b φ χ x (hk v).1 (hk v).2 (compactQ hQ (hk v).2)
    hlc cyclic hfac hx xf hχ hrep hφ hφK hφe hQ hb
  let μ : H v →* A := RestrictedProduct.mulSingleMonoidHom K v
  have hem (a : H v) : ι (e a) = μ a :=
    congrArg μ (e.symm_apply_apply a)
  have inv (u : U) (hu : fixed Q u.val) (c : H v) (hc : c∈Q') :
      π (ι c) (q u) = q u := by
    rw [←inter,←sub_eq_zero,←map_sub,zero]
    exact hu (e.symm c) ((hQ' _).mpr (by rwa [e.apply_symm_apply]))
  have transport (b : H v) (S : Finset (H v)) (hs : Reps Q b S) (u : U)
      (hu : fixed Q u.val) : (∑ a∈S, π (μ a) (q u)) = χ (e' b) • q u := by
    have hh := ht _ _ (HSP.mapReps e hQ' hs) (q u) (inv u hu)
    rw [Finset.sum_map] at hh
    change (∑ a∈S, π (ι (e a)) (q u)) = χ (e' (e.symm (e b))) • q u at hh
    simpa only [hem,e.symm_apply_apply] using hh
  have via (S : Finset (H v)) (u:U) (c:ℂ) :
      ((∑ a∈S, R a u.val) - c • u.val ∈ N) ↔ (∑ a∈S, π (μ a) (q u)) = c • q u := by
    let z := (∑ a∈S, ρ (μ a) u) - c • u
    have hz : z.val = (∑ a∈S, R a u.val) - c • u.val := by
      change U.subtype z = _
      unfold z
      rw [map_sub,map_sum,map_smul]
      rfl
    rw [←hz,←zero]
    unfold z
    rw [map_sub,map_sum,map_smul,sub_eq_zero]
    simp only [inter]
  intro ψ
  constructor
  · intro hψ b
    obtain ⟨S,hS⟩ := hex b
    let u : U := ⟨y',hy'⟩
    have hq : q u ≠ 0 := fun hz => hyn' ((zero _).mp hz)
    apply smul_left_injective ℂ hq
    exact ((via S u _).mp (hψ _ _ hS _ hy' hyf')).symm.trans (transport b S hS u hyf')
  intro hψ b S hS y hy hyf
  rw [hψ b]
  exact (via S ⟨y,hy⟩ _).mpr (transport b S hS _ hyf)


set_option maxHeartbeats 3000000 in
lemma innerClose {I B E : Type} [Fintype I] [DecidableEq I] [Field B] [Field E]
    [IsAlgClosed B] [TopologicalSpace E] (ι:B →+* E)
    {S : Set (MvPolynomial (ICv.Z I) ℤ)} {G : Subgroup (ICv.G I B)}
    (hG : ∀ g,g∈G ↔ ICv.good S g) (H : Subgroup (ICv.G I E))
    (e₀ e₁ : H ≃ₜ* H)
    (h₀ : ∃ j : ICv.G I E, ICv.good S j ∧ ∀ x:H, (e₀ x).val=j*x.val*j⁻¹)
    (h₁ : ∃ j : ICv.G I E, ICv.good S j ∧ ∀ x:H, (e₁ x).val=j*x.val*j⁻¹) :
    ∃ j : ICv.G I E, ICv.good S j ∧
      ∀ x:H, ((e₀.symm.trans e₁) x).val=j*x.val*j⁻¹ := by
  let : Algebra B E := ι.toAlgebra
  obtain ⟨u,hu,eu⟩ := h₀
  obtain ⟨v,hv,ev⟩ := h₁
  refine ⟨v*u⁻¹, ICv.div ι S G hG hv hu,?_⟩
  intro x
  have he := eu (e₀.symm x)
  rw [e₀.apply_symm_apply] at he
  change (e₁ (e₀.symm x)).val=_
  rw [ev,he]
  group

end SatChart


namespace Sat557
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeSection LiuWeyl LiuWeyl.WN
open scoped Pointwise

open C3.FrobWork IsLocalRing in
set_option maxHeartbeats 3000000 in
lemma frob557 {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (v : C3.Place F) [Finite (IsLocalRing.ResidueField v.val)]
    (V : ValuationSubring (AlgebraicClosure F))
    (hv : V.comap (algebraMap F (AlgebraicClosure F)) = v.val) :
    ∃ g : V.decompositionSubgroup F, ∀ x : V, V.valuation
      ((g⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1 := by
  have hp : (ringChar F).Prime := by rw [ringChar.eq F p];exact Fact.out
  obtain ⟨φ,eφ,fix⟩ := make_phi (v:=v) (A:=V) hv hp
  obtain ⟨g,hg⟩ := by_compact V φ
    (simultaneous_all V φ (fun _ hx => (hx.map φ).ne_zero) fix (fraction_all V))
  have hm : ∀ x∈V, g x ∈ V := by
    intro x hx
    obtain ⟨y,hy,_⟩ := hg ⟨x,hx⟩
    exact (show y.val = g x from hy) ▸ y.property
  have hd : g ∈ V.decompositionSubgroup F := by
    apply MulAction.mem_stabilizer_iff.mpr
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change g⁻¹ x ∈ V ↔ x ∈ V
    exact ⟨fun hx => by simpa using hm _ hx,LFD.inverseStable hm x⟩
  refine ⟨(⟨g,hd⟩ : V.decompositionSubgroup F)⁻¹,fun x => ?_⟩
  rw [inv_inv]
  obtain ⟨y,hy,ey⟩ := hg x
  change V.valuation (g x.val - x.val ^ Nat.card (ResidueField v.val)) < 1
  rw [←hy]
  let z := y - x ^ Nat.card (ResidueField v.val)
  have e : residue V z = 0 := by simp only [z,map_sub,map_pow,ey,eφ,sub_self]
  exact (V.valuation_lt_one_iff z).mp ((residue_eq_zero_iff z).mp e)

section
variable {F : Type} [Field F] {V : ValuationSubring (AlgebraicClosure F)}
  {n r : ℕ} {w : Fin n → Fin r → ℤ} {h e e' : Fin r → ℤ}
  {H : Subgroup (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ} {K : Subgroup H}
  {b b' : H} {t : V.valuation.Completion}

set_option maxHeartbeats 3000000 in
lemma upHigh (hb : Upper t w h b e) : High (fun i => pair (w i) h) 0 b.val.val := by
  intro i j hij
  have hlt : pair (w i) h < pair (w j) h := sub_neg.mp hij
  have ne : i ≠ j := fun eq => hlt.ne (congrArg (fun i => pair (w i) h) eq)
  rw [hb i j hlt.le,ite_eq_right ne]

set_option maxHeartbeats 3000000 in
lemma order_le
    (hK : ∀ x : H, x∈K ↔ ∀ i j, x.val.val i j ∈ (Valued.v (R:=V.valuation.Completion)).valuationSubring ∧
      x.val.inv i j ∈ (Valued.v (R:=V.valuation.Completion)).valuationSubring)
    (hb : Upper t w h b e) (hb' : Upper t w h b' e') (he : b⁻¹ * b' ∈ K)
    (i : Fin n) : Valued.v t ^ pair (w i) e' ≤ Valued.v t ^ pair (w i) e := by
  let d := b⁻¹ * b'
  have hd : High (fun i => pair (w i) h) 0 d.val.val := by
    have hm := ((upHigh hb).inv b.val.isUnit).mul (upHigh hb')
    rw [← Matrix.coe_units_inv] at hm
    exact hm
  have eq : b'.val.val i i = b.val.val i i * d.val.val i i := by
    have hm : b'.val.val = b.val.val * d.val.val := congrArg (fun x:H => x.val.val)
      (mul_inv_cancel_left b b').symm
    rw [hm,Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    intro j _ hne
    rcases le_or_gt (pair (w i) h) (pair (w j) h) with hij|hij
    · rw [hb _ _ hij,ite_eq_right (Ne.symm hne),zero_mul]
    rw [hd _ _ (sub_neg.mpr hij),mul_zero]
  rw [hb' _ _ le_rfl,hb _ _ le_rfl,ite_eq_left rfl,ite_eq_left rfl] at eq
  rw [← map_zpow₀,← map_zpow₀,eq,map_mul]
  exact mul_le_of_le_one_right zero_le ((hK d).mp he i i).1

set_option maxHeartbeats 3000000 in
lemma section_exists (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    {G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ} (mg : SatakeData.model G w D)
    (hK : ∀ x : H, x∈K ↔ ∀ i j, x.val.val i j ∈ (Valued.v (R:=V.valuation.Completion)).valuationSubring ∧
      x.val.inv i j ∈ (Valued.v (R:=V.valuation.Completion)).valuationSubring)
    (ht : t ≠ 0) (hv : Valued.v t < 1)
    (iw : ∀ x : H, ∃ b e, Upper t w h b e ∧ ∃ a ∈ K, x=b*a)
    (v : (Fin r → ℤ) → ℂ) :
    ∃ φ : H → ℂ, ∀ b e, Upper t w h b e → ∀ a∈K, φ (b*a) = v e := by
  choose B J hB ha using iw
  refine ⟨fun x => v (J x),fun b e hb a ha' => ?_⟩
  obtain ⟨a',ha'',he⟩ := ha (b*a)
  have hex : b⁻¹ * B (b*a) ∈ K := by
    have hh : b⁻¹ * B (b*a) = a * a'⁻¹ := by rw [inv_mul_eq_iff_eq_mul,←mul_assoc,eq_mul_inv_iff_mul_eq];exact he.symm
    rw [hh];exact K.mul_mem ha' (K.inv_mem ha'')
  have hex' : (B (b*a))⁻¹ * b ∈ K := by simpa using K.inv_mem hex
  apply congrArg v
  apply mg.grade_inj
  intro i
  exact (zpow_right_injective₀ (pos_iff_ne_zero.mpr
    ((map_ne_zero (Valued.v (R:=V.valuation.Completion))).mpr ht)) hv.ne)
    (le_antisymm (order_le hK hb (hB _) hex i) (order_le hK (hB _) hb hex' i))
end

set_option maxHeartbeats 3000000 in
lemma local_sat (realize : (by
  classical
  exact
    ∀ (p n r: ℕ) [Fact p.Prime] (F k: Type) [Field F] [CharP F p]
      [Field k] [IsAlgClosed k] (ι: k ≃+* ℂ)
      (v: ValuationSubring F) [IsDiscreteValuationRing v] [Finite (IsLocalRing.ResidueField v)],
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let T := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=T w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (T w t)) → ∃ t, g.val=T w t) ∧
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let q := Nat.card (IsLocalRing.ResidueField v)
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ) (L: Subgroup (M k)ˣ)
      (V: ValuationSubring B) (σ τ: Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let inc := fun x: B => (↑(WithVal.toVal V.valuation x): E)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := closure {a: M E | ∃ b, desc b ∧ ∀ i j, a i j=inc (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    0 < n → (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    V.comap (algebraMap F B)=v → (∀ a∈V.inertiaSubgroup F, C a.val) →
    ∀ (H: Subgroup (M E)ˣ) (K: Subgroup H),
    let base := closure (Set.range fun x: F => inc (algebraMap F B x))
    let unif := fun t:E => t∈base ∧ t ≠ 0 ∧ (∀ x∈base,
      (x∈O ∧ (x=0 ∨ x⁻¹ ∉ O)) ↔ ∃ y∈base, y∈O ∧ x=t*y)
    let upper := fun (t:E) (b: H) (e: X) => ∀ i j, deg h i ≤ deg h j →
      b.val.val i j=if i=j then t ^ deg e i else 0
    let norm := fun (t:E) (y: J → kˣ) (f: H → ℂ) => ∀ b e, upper t b e →
      ∀ a∈K, f (b*a)=(∏ i, ι (y i).val ^ e i) *
        (Real.sqrt (q: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))
    let reps := fun (b: H) (R: Finset H) =>
      (∀ a∈R, a∈DoubleCoset.doubleCoset b K K) ∧
      ∀ a: H, a∈DoubleCoset.doubleCoset b K K →
        ∃! y: ↥R, y.val⁻¹ * a∈K
    (∀ x, x∈H ↔ eqs x ∧ x.val∈loc) →
    (∀ x: H, x∈K ↔ ∀ i j, x.val.val i j∈O ∧ x.val.inv i j∈O) →
    let point := fun (χ:H → ℂ) (z:J → kˣ) => ∀ t, unif t →
      ∃ φ:H → ℂ, norm t z φ ∧ ∀ b R, reps b R → (∑ y∈R, φ y) = χ b
    (∃ t, unif t) ∧ (∀ b:H, ∃ R, reps b R) ∧
    (∀ t, unif t → ∀ x:H, ∃ b e, upper t b e ∧ ∃ a∈K, x=b*a) ∧
    (∀ (d:H → ℕ) (χ:H → ℂ),
      (∀ b R, reps b R → d b=R.card) → χ 1=1 →
      (∀ b, ∀ a∈K, ∀ c∈K, χ (a*b*c) = χ b) →
      (∀ a b R S, reps a R → reps b S →
        (∑ x∈R, ∑ y∈S, χ (x*y) / (d (x*y):ℂ)) = χ a * χ b) →
      ∃ z, point χ z) ∧
    ∀ (Y:Type) [AddCommGroup Y] [Module ℂ Y] (π:Representation ℂ H Y),
    let fixed := fun y:Y => ∀ a∈K, π a y=y
    let op := fun (R:Finset H) (y:Y) => ∑ a∈R, π a y
    (∀ y, fixed y → ∀ a b R S, reps a R → reps b S →
      fixed (op R y) ∧ op R (op S y) = op S (op R y))))
    (inject : (by
  classical
  exact
    ∀ (p n r: ℕ) [Fact p.Prime] (F k: Type) [Field F] [CharP F p]
      [Field k] [IsAlgClosed k] (ι: k ≃+* ℂ)
      (v: ValuationSubring F) [IsDiscreteValuationRing v] [Finite (IsLocalRing.ResidueField v)],
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let T := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=T w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (T w t)) → ∃ t, g.val=T w t) ∧
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let q := Nat.card (IsLocalRing.ResidueField v)
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ) (L: Subgroup (M k)ˣ)
      (V: ValuationSubring B) (σ τ: Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let inc := fun x: B => (↑(WithVal.toVal V.valuation x): E)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := closure {a: M E | ∃ b, desc b ∧ ∀ i j, a i j=inc (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    0 < n → (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    V.comap (algebraMap F B)=v → (∀ a∈V.inertiaSubgroup F, C a.val) →
    ∀ (g: V.decompositionSubgroup F) (H: Subgroup (M E)ˣ) (K: Subgroup H) (t: E)
      (z z': J → kˣ) (φ ψ: H → ℂ),
    let base := closure (Set.range fun x: F => inc (algebraMap F B x))
    let upper := fun (b: H) (e: X) => ∀ i j, deg h i ≤ deg h j →
      b.val.val i j=if i=j then t ^ deg e i else 0
    let norm := fun (y: J → kˣ) (f: H → ℂ) => ∀ b e, upper b e →
      ∀ a∈K, f (b*a)=(∏ i, ι (y i).val ^ e i) *
        (Real.sqrt (q: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))
    let reps := fun (b: H) (R: Finset H) =>
      (∀ a∈R, a∈DoubleCoset.doubleCoset b K K) ∧
      ∀ a: H, a∈DoubleCoset.doubleCoset b K K →
        ∃! y: ↥R, y.val⁻¹ * a∈K
    (∀ x: V, V.valuation ((g⁻¹).val x.val - x.val ^ q) < 1) →
    (∀ x, x∈H ↔ eqs x ∧ x.val∈loc) →
    (∀ x: H, x∈K ↔ ∀ i j, x.val.val i j∈O ∧ x.val.inv i j∈O) →
    t∈base → t ≠ 0 → (∀ x∈base,
      (x∈O ∧ (x=0 ∨ x⁻¹ ∉ O)) ↔ ∃ y∈base, y∈O ∧ x=t*y) →
    (∀ x: H, ∃ b e, upper b e ∧ ∃ a∈K, x=b*a) →
    norm z φ → norm z' ψ →
    (∀ b: H, (∃ R, reps b R) ∧ ∀ R, reps b R → (∑ y∈R, φ y)=(∑ y∈R, ψ y)) →
    ∃ a: L, T u z' = a.val.val * T u z * act g.val a.val.inv)) : (by
  classical
  exact
    ∀ (p n r:ℕ) [Fact p.Prime]
      (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [Field k] [IsAlgClosed k] (ι:k ≃+* ℂ),
    let I:=Fin n
    let J:=Fin r
    let X:=J→ ℤ
    let M:=fun R:Type=>Matrix I I R
    let pair:=fun a b:X=>∑ i,a i * b i
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let Z:=Bool × I × I
    let coord:=fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥) ∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i))
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X × X)) (h:X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ)
      (V:P→ ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
    let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
    let desc:=fun a:M B=>(∀ i j,IsSeparable F (a i j)) ∧
      ∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc:=fun v=>closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    0 < n→ (∀ g,g∈G↔eqs g) →
    model B G w D→ model k L u (D.image Prod.swap) →
    (∀ d∈D,pair d.1 h≠0) →
    IsOpen (σ.ker:Set Γ)→ fix h →
    (∀ g:Γ,(C g↔τ g=1) ∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val) ∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i,w (σ g i)=w i)→ C g)) →
    (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
      (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t) →
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j) →
    (∀ v,(V v).comap (algebraMap F B)=v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let good:=fun v:P=>(∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      (∀ g,g∈H v↔eqs g∧g.val∈loc v) ∧
      (∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)
    ∀ v:P,good v→
        let fr:=fun g:(V v).decompositionSubgroup F =>
          ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
        let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
          (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
        let reps:=fun (Q:Subgroup (H v)) (b:H v) (S:Finset (H v)) =>
          (∀ a∈S,a∈DoubleCoset.doubleCoset b Q Q) ∧
          ∀ a:H v,a∈DoubleCoset.doubleCoset b Q Q →
            ∃! y:↥S,y.val⁻¹ * a∈Q
        let sat:=fun (χ:H v→ ℂ) (t:E v) (z:J→ kˣ)=>
          let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
            b.val.val i j=if i=j then t ^ deg e i else 0
          (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a) ∧
          ∃ φ:H v→ ℂ,
            (∀ b e,upper b e → ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
              (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))) ∧
            ∀ b S,reps (K v) b S→ (∑ y∈S,φ y)=χ b
        (∃ g,fr g)∧(∃ t,unif t)∧(∀ b,∃ S,reps (K v) b S)∧
        (∀ (Y:Type) [AddCommGroup Y] [Module ℂ Y] (π:Representation ℂ (H v) Y),
          let fixed := fun y:Y => ∀ a∈K v, π a y=y
          let op := fun (R:Finset (H v)) (y:Y) => ∑ a∈R, π a y
          ∀ y, fixed y → ∀ a b R S, reps (K v) a R → reps (K v) b S →
            fixed (op R y) ∧ op R (op S y) = op S (op R y)) ∧
        ∀ (d:H v → ℕ) (χ:H v → ℂ),
          (∀ b R, reps (K v) b R → d b=R.card) → χ 1=1 →
          (∀ b, ∀ a∈K v, ∀ c∈K v, χ (a*b*c) = χ b) →
          (∀ a b R S, reps (K v) a R → reps (K v) b S →
            (∑ x∈R, ∑ y∈S, χ (x*y) / (d (x*y):ℂ)) = χ a * χ b) →
          ∃ z:J→ kˣ, (∀ t,unif t→ sat χ t z) ∧
          (∀ g,fr g→ ∀ t,unif t→ ∀ w,(sat χ t w ↔
            ∃ a:L,T u w=a.val.val * T u z * act g.val a.val.inv)) ∧
          ∀ t,unif t→ ∃ φ:H v→ ℂ,
           (∀ (b:H v) e,(∀ i j,deg h i ≤ deg h j →
             b.val.val i j=if i=j then t ^ deg e i else 0) →
             ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
               (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))) ∧
           φ 1=1 ∧ (∀ x a, a∈K v → φ (x*a) = φ x) ∧
           ∀ b R, reps (K v) b R → ∀ x, (∑ y∈R,φ (x*y)) = χ b * φ x) := by
  classical
  intro p n r hp F k fF alg ff fk ak ι I J X M pair ev T Z coord pin model B Γ P q
    S w u D h G L V σ τ E O inc desc loc act C eqs deg pos fix simple
    hn hg mg ml hd ho fh hσ pL pG hv H K good v hgood fr base unif reps sat
  obtain ⟨hi,hH,hK⟩ := hgood
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  have : IsDiscreteValuationRing v.val := v.property
  have : Finite (IsLocalRing.ResidueField v.val) := C3.FrobWork.residue_finite F (ZMod p) v
  have hfr : ∃ g, fr g := frob557 (p:=p) v (V v) (hv v)
  have hq : 0 < q v := Nat.card_pos
  have hQ : (Real.sqrt (q v : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
  obtain ⟨ht₀,hR,iw,hs,hcomm⟩ :=
    realize p n r F k ι v.val S w u D h G L (V v) σ τ hn hg mg ml hd ho fh hσ pL pG
      (hv v) hi (H v) (K v) hH hK
  refine ⟨hfr,ht₀,hR,hcomm,?_⟩
  intro d χ hd' hu hb hm
  obtain ⟨z,hz⟩ := hs d χ hd' hu hb hm
  refine ⟨z,fun t ht => ⟨iw t ht,hz t ht⟩,?_,?_⟩
  · intro g hF t ht z'
    obtain ⟨φ,hφ,eφ⟩ := hz t ht
    have hit := iw t ht
    obtain ⟨hb,hn',hp'⟩ := ht
    constructor
    · rintro ⟨_,ψ,hψ,eψ⟩
      apply inject p n r F k ι v.val S w u D h G L (V v) σ τ hn hg mg ml hd ho fh hσ pL pG
        (hv v) hi g (H v) (K v) t z z' φ ψ hF hH hK hb hn' hp' hit hφ hψ
      exact fun b => ⟨hR b,fun R hr => (eφ b R hr).trans (eψ b R hr).symm⟩
    · intro hw
      have hl : Valued.v t < 1 := by
        obtain ⟨ho',ho''⟩ := (hp' t hb).mpr ⟨1,by
          change (1 : E v) ∈ SatakeData.Frozen.fieldBase (V v)
          exact one_mem _,one_mem _,(mul_one _).symm⟩
        refine lt_of_le_of_ne (show Valued.v t ≤ 1 from ho') ?_
        intro he
        apply ho''.resolve_left hn'
        change Valued.v (t⁻¹) ≤ 1
        rw [map_inv₀,he,inv_one]
      obtain ⟨ψ,hψ⟩ := section_exists (V:=V v) (H:=H v) (w:=w) (h:=h) D mg hK hn' hl hit
        (SatakeSection.weight ι z' (Real.sqrt (q v:ℝ):ℂ) pos)
      have hh := Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution
        p n r F k ι v.val S w u D h G L (V v) σ τ hn hg mg ml hd ho fh hσ pL pG
        (hv v) hi g (H v) (K v) t z z' φ ψ hF hH hK hb hn' hp' hit hφ hψ hw
      have law := SatakeSection.normalized (H := H v) (w := w) (h := h) (K := K v)
        ι z hQ pos hn' hit φ hφ
      have law' := SatakeSection.normalized (H := H v) (w := w) (h := h) (K := K v)
        ι z' hQ pos hn' hit ψ hψ
      refine ⟨hit,ψ,hψ,fun b R hr => ?_⟩
      exact ((SatakeSection.convolution law law').mpr hh b R hr).symm.trans (eφ b R hr)
  · intro t ht
    obtain ⟨φ,hφ,eφ⟩ := hz t ht
    have law := SatakeSection.normalized (H := H v) (w := w) (h := h) (K := K v)
      ι z hQ pos ht.2.1 (iw t ht) φ hφ
    refine ⟨φ,hφ,law.1,law.2.1,fun b R hr x => ?_⟩
    rw [SatakeSection.eigen law hr,eφ _ _ hr]
end
end Sat557

namespace HSP
open SatakeSection ResearchSupport.Defs.Ramanujan TMA ITw EnvB

def ResolveProp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Infinite F] [CharP F p]
    {n r : ℕ} {v : Place F} [Finite (IsLocalRing.ResidueField v.val)]
    {V : ValuationSubring (B F)} {σ : G F →* Equiv.Perm (Fin n)}
    {S : Set (MvPolynomial (ICv.Z (Fin n)) ℤ)} {w : Fin n → Fin r → ℤ}
    {D : Finset ((Fin r → ℤ) × (Fin r → ℤ))} {h : Fin r → ℤ}
    {G₀ : Subgroup (ICv.G (Fin n) (B F))} {H : Subgroup (ICv.G (Fin n) (E V))},
    (∀ x, x ∈ G₀ ↔ ICv.good S x) → SatakeData.model G₀ w D →
    (∀ d∈D, SatakeData.pairing d.1 h ≠ 0) → IsOpen (σ.ker : Set (G F)) →
    (∀ g i, SatakeData.grade w h (σ g i) = SatakeData.grade w h i) →
    EnvB.stable G₀ σ → V.comap (algebraMap F (B F))=v.val →
    (∀ a∈V.inertiaSubgroup F, σ a.val=1) →
    (∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ Loc (splitD F (Fin n)) σ (coeV V)) →
    ∀ (t : E V) (α : H ≃ₜ* H), (∃ j, ICv.good S j ∧ ∀ x:H,(α x).val=j*x.val*j⁻¹) →
    ∃ y : H, ∀ x e, Upper t w h x e → Upper t w h (y * α.symm x * y⁻¹) e

set_option maxHeartbeats 3000000 in
theorem master (realize : (by
  classical
  exact
    ∀ (p n r: ℕ) [Fact p.Prime] (F k: Type) [Field F] [CharP F p]
      [Field k] [IsAlgClosed k] (ι: k ≃+* ℂ)
      (v: ValuationSubring F) [IsDiscreteValuationRing v] [Finite (IsLocalRing.ResidueField v)],
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let T := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=T w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (T w t)) → ∃ t, g.val=T w t) ∧
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let q := Nat.card (IsLocalRing.ResidueField v)
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ) (L: Subgroup (M k)ˣ)
      (V: ValuationSubring B) (σ τ: Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let inc := fun x: B => (↑(WithVal.toVal V.valuation x): E)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := closure {a: M E | ∃ b, desc b ∧ ∀ i j, a i j=inc (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    0 < n → (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    V.comap (algebraMap F B)=v → (∀ a∈V.inertiaSubgroup F, C a.val) →
    ∀ (H: Subgroup (M E)ˣ) (K: Subgroup H),
    let base := closure (Set.range fun x: F => inc (algebraMap F B x))
    let unif := fun t:E => t∈base ∧ t ≠ 0 ∧ (∀ x∈base,
      (x∈O ∧ (x=0 ∨ x⁻¹ ∉ O)) ↔ ∃ y∈base, y∈O ∧ x=t*y)
    let upper := fun (t:E) (b: H) (e: X) => ∀ i j, deg h i ≤ deg h j →
      b.val.val i j=if i=j then t ^ deg e i else 0
    let norm := fun (t:E) (y: J → kˣ) (f: H → ℂ) => ∀ b e, upper t b e →
      ∀ a∈K, f (b*a)=(∏ i, ι (y i).val ^ e i) *
        (Real.sqrt (q: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))
    let reps := fun (b: H) (R: Finset H) =>
      (∀ a∈R, a∈DoubleCoset.doubleCoset b K K) ∧
      ∀ a: H, a∈DoubleCoset.doubleCoset b K K →
        ∃! y: ↥R, y.val⁻¹ * a∈K
    (∀ x, x∈H ↔ eqs x ∧ x.val∈loc) →
    (∀ x: H, x∈K ↔ ∀ i j, x.val.val i j∈O ∧ x.val.inv i j∈O) →
    let point := fun (χ:H → ℂ) (z:J → kˣ) => ∀ t, unif t →
      ∃ φ:H → ℂ, norm t z φ ∧ ∀ b R, reps b R → (∑ y∈R, φ y) = χ b
    (∃ t, unif t) ∧ (∀ b:H, ∃ R, reps b R) ∧
    (∀ t, unif t → ∀ x:H, ∃ b e, upper t b e ∧ ∃ a∈K, x=b*a) ∧
    (∀ (d:H → ℕ) (χ:H → ℂ),
      (∀ b R, reps b R → d b=R.card) → χ 1=1 →
      (∀ b, ∀ a∈K, ∀ c∈K, χ (a*b*c) = χ b) →
      (∀ a b R S, reps a R → reps b S →
        (∑ x∈R, ∑ y∈S, χ (x*y) / (d (x*y):ℂ)) = χ a * χ b) →
      ∃ z, point χ z) ∧
    ∀ (Y:Type) [AddCommGroup Y] [Module ℂ Y] (π:Representation ℂ H Y),
    let fixed := fun y:Y => ∀ a∈K, π a y=y
    let op := fun (R:Finset H) (y:Y) => ∑ a∈R, π a y
    (∀ y, fixed y → ∀ a b R S, reps a R → reps b S →
      fixed (op R y) ∧ op R (op S y) = op S (op R y))))
    (inject : (by
  classical
  exact
    ∀ (p n r: ℕ) [Fact p.Prime] (F k: Type) [Field F] [CharP F p]
      [Field k] [IsAlgClosed k] (ι: k ≃+* ℂ)
      (v: ValuationSubring F) [IsDiscreteValuationRing v] [Finite (IsLocalRing.ResidueField v)],
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let T := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=T w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (T w t)) → ∃ t, g.val=T w t) ∧
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let q := Nat.card (IsLocalRing.ResidueField v)
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ) (L: Subgroup (M k)ˣ)
      (V: ValuationSubring B) (σ τ: Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let inc := fun x: B => (↑(WithVal.toVal V.valuation x): E)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := closure {a: M E | ∃ b, desc b ∧ ∀ i j, a i j=inc (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    0 < n → (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    V.comap (algebraMap F B)=v → (∀ a∈V.inertiaSubgroup F, C a.val) →
    ∀ (g: V.decompositionSubgroup F) (H: Subgroup (M E)ˣ) (K: Subgroup H) (t: E)
      (z z': J → kˣ) (φ ψ: H → ℂ),
    let base := closure (Set.range fun x: F => inc (algebraMap F B x))
    let upper := fun (b: H) (e: X) => ∀ i j, deg h i ≤ deg h j →
      b.val.val i j=if i=j then t ^ deg e i else 0
    let norm := fun (y: J → kˣ) (f: H → ℂ) => ∀ b e, upper b e →
      ∀ a∈K, f (b*a)=(∏ i, ι (y i).val ^ e i) *
        (Real.sqrt (q: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))
    let reps := fun (b: H) (R: Finset H) =>
      (∀ a∈R, a∈DoubleCoset.doubleCoset b K K) ∧
      ∀ a: H, a∈DoubleCoset.doubleCoset b K K →
        ∃! y: ↥R, y.val⁻¹ * a∈K
    (∀ x: V, V.valuation ((g⁻¹).val x.val - x.val ^ q) < 1) →
    (∀ x, x∈H ↔ eqs x ∧ x.val∈loc) →
    (∀ x: H, x∈K ↔ ∀ i j, x.val.val i j∈O ∧ x.val.inv i j∈O) →
    t∈base → t ≠ 0 → (∀ x∈base,
      (x∈O ∧ (x=0 ∨ x⁻¹ ∉ O)) ↔ ∃ y∈base, y∈O ∧ x=t*y) →
    (∀ x: H, ∃ b e, upper b e ∧ ∃ a∈K, x=b*a) →
    norm z φ → norm z' ψ →
    (∀ b: H, (∃ R, reps b R) ∧ ∀ R, reps b R → (∑ y∈R, φ y)=(∑ y∈R, ψ y)) →
    ∃ a: L, T u z' = a.val.val * T u z * act g.val a.val.inv))
    (resolve : ResolveProp) : (by
  classical
  exact
    ∀ (p n r:ℕ) [Fact p.Prime]
      (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [Field k] [IsAlgClosed k] (ι:k ≃+* ℂ),
    let I:=Fin n
    let J:=Fin r
    let X:=J→ ℤ
    let M:=fun R:Type=>Matrix I I R
    let pair:=fun a b:X=>∑ i,a i * b i
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let Z:=Bool × I × I
    let coord:=fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥) ∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i))
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X × X)) (h:X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ)
      (V:P→ ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
    let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
    let desc:=fun a:M B=>(∀ i j,IsSeparable F (a i j)) ∧
      ∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc:=fun v=>closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    0 < n→ (∀ g,g∈G↔eqs g) →
    model B G w D→ model k L u (D.image Prod.swap) →
    (∀ d∈D,pair d.1 h≠0) →
    IsOpen (σ.ker:Set Γ)→ fix h →
    (∀ g:Γ,(C g↔τ g=1) ∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val) ∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i,w (σ g i)=w i)→ C g)) →
    (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
      (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t) →
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j) →
    (∀ v,(V v).comap (algebraMap F B)=v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let good:=fun v:P=>(∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      (∀ g,g∈H v↔eqs g∧g.val∈loc v) ∧
      (∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)
    (∀ v,IsOpen (K v:Set (H v)) ∧ IsCompact (K v:Set (H v))) →
    let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
    let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
    let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
    ∀ (f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
    let R:=fun (v:P) (a:H v)=>tr (RestrictedProduct.mulSingle K v a)
    N ≤ span f→ f∉N→ (∀ g∈N,∀ a,tr a g∈N)→
      (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f)) →
      (∀ J:Subgroup A,IsOpen (J:Set A)→ ∃ Y:Submodule ℂ (A→ ℂ),
        FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y) →
    ∀ v:P,good v→
        let fixed:=fun (Q:Subgroup (H v)) (y:A→ ℂ)=>∀ b∈Q,R v b y-y∈N
        let chart:=fun (Q:Subgroup (H v)) (e:H v ≃ₜ* H v)=>
          (∃ j:(M (E v))ˣ,eqs j ∧ ∀ x:H v,(e x).val=j*x.val*j⁻¹) ∧
          (∀ x:H v,x∈Q ↔ e x∈K v) ∧ (∃ y∈span f,y∉N∧fixed Q y)
        let fr:=fun g:(V v).decompositionSubgroup F =>
          ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
        let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
          (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
        let reps:=fun (Q:Subgroup (H v)) (b:H v) (S:Finset (H v)) =>
          (∀ a∈S,a∈DoubleCoset.doubleCoset b Q Q) ∧
          ∀ a:H v,a∈DoubleCoset.doubleCoset b Q Q →
            ∃! y:↥S,y.val⁻¹ * a∈Q
        let eig:=fun (Q:Subgroup (H v)) (χ:H v→ ℂ) =>
          ∀ b S,reps Q b S→ ∀ y∈span f,fixed Q y→
            (∑ a∈S,R v a y) - χ b • y∈N
        let sat:=fun (χ:H v→ ℂ) (t:E v) (z:J→ kˣ)=>
          let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
            b.val.val i j=if i=j then t ^ deg e i else 0
          (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a) ∧
          ∃ φ:H v→ ℂ,
            (∀ b e,upper b e → ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
              (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))) ∧
            ∀ b S,reps (K v) b S→ (∑ y∈S,φ y)=χ b
        (∃ Q e,chart Q e) →
        (∃ g,fr g)∧(∃ t,unif t)∧(∀ b,∃ S,reps (K v) b S)∧
        ∃ χ:H v→ ℂ,
          (∀ Q e,chart Q e→
            (∀ b,∃ S,reps Q b S) ∧
            ∀ ψ:H v→ ℂ,(eig Q ψ ↔ ∀ b,ψ b=χ (e b))) ∧
          ∃ z:J→ kˣ, (∀ t,unif t→ sat χ t z) ∧
          ∀ g,fr g→ ∀ t,unif t→ ∀ w,(sat χ t w ↔
            ∃ a:L,T u w=a.val.val * T u z * act g.val a.val.inv)) := by
  classical
  intro p n r hp F k fF alg ff fk ak ι I J X M pair ev T Z coord pin model B Γ P q
    S w u D h G₀ L V σ τ E O inc desc loc act C eqs deg pos fix simple
    hn hg mg ml hd ho fh hσ pL pG hv H K good hk A tr span f N R hN hfn hn' hsp hadm
    v hgood fixed chart fr base unif reps eig sat hex
  obtain ⟨hfr,ht₀,hrep,hcomm,hs⟩ := Sat557.local_sat realize inject
    p n r F k ι S w u D h G₀ L V σ τ hn hg mg ml hd ho fh hσ pL pG hv H K v hgood
  refine ⟨hfr,ht₀,hrep,?_⟩
  obtain ⟨t,ht⟩ := ht₀
  let Inner := fun α : H v ≃ₜ* H v => ∃ j : (M (E v))ˣ, ICv.good S j ∧
    ∀ x:H v,(α x).val=j*x.val*j⁻¹
  let Sect := fun φ : H v → ℂ => ∃ z : J → kˣ,
    (∀ x : H v, ∃ b e, Upper t w h b e ∧ ∃ a ∈ K v, x=b*a) ∧
    ∀ b e, Upper t w h b e → ∀ a∈K v, φ (b*a)=weight ι z (Real.sqrt (q v:ℝ):ℂ) pos e
  have hg' : ∀ x, x ∈ G₀ ↔ ICv.good S x := hg
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  have : Infinite (RatFunc (ZMod p)) := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  have : Finite (IsLocalRing.ResidueField v.val) := C3.FrobWork.residue_finite F (ZMod p) v
  have hq : 0 < q v := Nat.card_pos
  have hQ : (Real.sqrt (q v:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
  have hloc : loc v = Loc (splitD F (Fin n)) σ (coeV (V v)) := DescJ.loc_unfold σ (V v)
  have hH : ∀ x, x ∈ H v ↔ ICv.good S x ∧ x.val ∈ Loc (splitD F (Fin n)) σ (coeV (V v)) := by
    rw [←hloc]
    exact hgood.2.1
  have hstab : EnvB.stable G₀ σ := fun a => (hσ a).2.1
  have hres := resolve p (v:=v) (n:=n) (r:=r) (w:=w) (h:=h) hg' mg hd ho fh hstab
    (hv v) hgood.1 hH t
  have hsec' : ∀ α, Inner α → ∀ φ, Sect φ → ∃ b, ∀ g∈Submodule.span ℂ (Set.range fun a => HSP.tr a φ),
       (∀ c, α c ∈ K v → HSP.tr c g=g) → ∃ z : ℂ, ∀ h, g h=z * φ (b * α h) := by
    rintro α ha φ ⟨z,iw,hφ⟩
    obtain ⟨y,hy⟩ := hres α ha
    let Q := (K v).comap α.toMulEquiv.toMonoidHom
    exact ⟨α y⁻¹,HSP.hsec (Q:=Q) ι z hQ pos ht.2.1 iw φ hφ α (fun _ => Iff.rfl) y hy⟩
  have hinner : ∀ e₀ e₁, Inner e₀ → Inner e₁ → Inner (e₀.symm.trans e₁) :=
    SatChart.innerClose (coeV (V v)) hg' (H v)
  have hs' := SatChart.allSchur P (fun i => ↥(H i)) K v hk f N hN hfn hn' hsp hadm
    Inner Sect hinner hex hrep hcomm
  obtain ⟨d,χ,hχ,hall⟩ := hs' (by
    intro d χ hc
    obtain ⟨z,hz,_,hφ⟩ := hs d χ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    obtain ⟨φ,hnorm,hh⟩ := hφ t ht
    exact ⟨φ,⟨z,(hz t ht).1,hnorm⟩,hh⟩) hsec'
  obtain ⟨z,hz,hu,_⟩ := hs d χ hχ.1 hχ.2.1 hχ.2.2.1 hχ.2.2.2
  exact ⟨χ,hall,z,hz,hu⟩

end HSP

/- A change of hyperspecial chart is adjusted using a descended point of the open cell. -/

namespace InnerFlag
open LiuWeyl LiuWeyl.WY LiuWeyl.WN SatakeData
noncomputable section
variable {E : Type} [Field E] {n : ℕ} {v : Fin n → ℤ} {g : (M E n)ˣ}
    {U : M E n} {A : M E n} {d : Fin n → E}

def trans (ρ : Equiv.Perm (Fin n)) (f : E →+ E) (Y : M E n) :=
  Matrix.of fun i j => f (Y (ρ.symm i) (ρ.symm j))

set_option maxHeartbeats 3000000 in
theorem lowerFix (hu : Lower v U) (hq : High v 0 (U*g.inv))
    (had : A*g.inv = g.inv * Matrix.diagonal d)
    (hne : ∀ i j, v i < v j → d i ≠ d j)
    (ρ : Equiv.Perm (Fin n)) (hv : ∀ i, v (ρ i) = v i)
    (f : E →+ E) (ho : f 1 = 1)
    (hM : ∀ x i j, f (x * A i j) = f x * A (ρ i) (ρ j))
    (hD : ∀ x i, f (d i * x) = d i * f x) :
    trans ρ f U = U := by
  have hvs (i) : v (ρ.symm i) = v i := by simpa only [Equiv.apply_symm_apply] using (hv (ρ.symm i)).symm
  have hl : Lower v (trans ρ f U) := by
    intro i j hij
    simp only [trans,Matrix.of_apply,hu _ _ (show v (ρ.symm j) ≤ v (ρ.symm i) by rwa [hvs,hvs])]
    by_cases e : i = j <;> simp [Matrix.one_apply,e,ho]
  have hr (X : M E n) (l : Fin n) :
      trans ρ f (X*A - d l • X) = trans ρ f X * A - d l • trans ρ f X := by
    ext i j
    simp only [trans,Matrix.of_apply, Matrix.sub_apply,Matrix.mul_apply,Matrix.smul_apply,
      smul_eq_mul,map_sub,map_sum,hD]
    congr 1
    apply Fintype.sum_equiv ρ
    intro a
    rw [hM,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  have step (X : M E n) (l i j : Fin n) :
      ((X*A - d l • X)*g.inv) i j = (X*g.inv) i j * (d j - d l) := by
    rw [sub_mul,mul_assoc,had,←mul_assoc,smul_mul_assoc,
      Matrix.sub_apply, Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul]
    ring
  have kill (s : Finset (Fin n)) :
      ∃ Z : M E n, ∀ i j,
      (Z*g.inv) i j = (U*g.inv) i j * ∏ l ∈ s, (d j - d l) ∧
      (trans ρ f Z*g.inv) i j = (trans ρ f U*g.inv) i j * ∏ l ∈ s, (d j - d l) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨U,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨Z,hZ⟩ := ih
      refine ⟨Z*A - d a • Z,fun i j => ?_⟩
      rw [hr, step, step, (hZ _ _).1, (hZ _ _).2,Finset.prod_insert ha]
      constructor <;> ring
  have ht : High v 0 (trans ρ f U * g.inv) := by
    intro i j hij
    let s := Finset.univ.filter fun l => v l ≤ v i
    obtain ⟨Z,hZ⟩ := kill s
    have he (l) : (Z*g.inv) (ρ.symm i) l = 0 := by
      rw [(hZ _ _).1]
      by_cases hh : v l ≤ v i
      · rw [Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ l,hh⟩ : l ∈ s)
              (show d l - d l = 0 from sub_self _),mul_zero]
      rw [hq _ _ (by rw [hvs];omega),zero_mul]
    have he' (l) : Z (ρ.symm i) l = 0 := by
      have e : (Z*g.inv*g.val) (ρ.symm i) l = 0 := by rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun a _ => by rw [he,zero_mul]
      rwa [mul_assoc,g.inv_val,mul_one] at e
    have he'' : (trans ρ f Z*g.inv) i j = 0 := by
      simp only [Matrix.mul_apply,trans,Matrix.of_apply,he',map_zero,zero_mul,Finset.sum_const_zero]
    rw [(hZ _ _).2] at he''
    apply (mul_eq_zero.mp he'').resolve_right
    exact Finset.prod_ne_zero_iff.mpr fun l hl =>
      sub_ne_zero.mpr (hne l j (lt_of_le_of_lt (Finset.mem_filter.mp hl).2 (sub_neg.mp hij))).symm
  apply hl.unique hu
  have hx := ht.mul (hq.inv (hu.unit.mul g⁻¹.isUnit))
  have hm : (U*g.inv)⁻¹ = g.val * U⁻¹ := by
    rw [Matrix.mul_inv_rev,show g.inv⁻¹ = g.val from Matrix.inv_eq_left_inv g.val_inv]
  rw [hm,mul_assoc,←mul_assoc g.inv,g.inv_val,one_mul,add_zero] at hx
  exact hx
end
end InnerFlag

namespace InnerFlag
open LiuWeyl LiuWeyl.WY LiuWeyl.WN SatakeData
noncomputable section
variable {E : Type} [Field E] {n : ℕ} {v : Fin n → ℤ} {g : (M E n)ˣ}
    {U : M E n} {A : M E n} {d : Fin n → E}
open LiuWeyl.WG LiuWeyl.WC SatakeLeading
variable {B : Type} [Field B] [IsAlgClosed B]
  {G : Subgroup (M B n)ˣ} {P : Subgroup (M E n)ˣ}
  {r : ℕ} {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h : Lattice r} {S : Set (MvPolynomial (Bi n) ℤ)}

set_option maxHeartbeats 3000000 in
lemma descended (hu : Lower v U) (hq : High v 0 (U*g.inv))
    (had : A*g.inv = g.inv * Matrix.diagonal d)
    (hne : ∀ i j, v i < v j → d i ≠ d j)
    (L : Subfield E) (ρ : Equiv.Perm (Fin n)) (hv : ∀ i, v (ρ i) = v i)
    (τ : E ≃+* E) (ha : ∀ i j, A i j ∈ L)
    (hs : ∀ i j, τ (A i j) = A (ρ i) (ρ j))
    (hd : ∀ i, d i ∈ L) (ht : ∀ i, τ (d i) = d i) :
    (∀ i j, U i j ∈ L) ∧ ∀ i j, τ (U (ρ.symm i) (ρ.symm j)) = U i j := by
  constructor
  · obtain ⟨q,hq'⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L E)
      (LinearMap.ker_eq_bot.mpr (algebraMap L E).injective)
    let r := (Algebra.linearMap L E).comp q
    have re (x : E) (hx : x ∈ L) : r x = x :=
      congrArg (Algebra.linearMap L E) (LinearMap.congr_fun hq' ⟨x,hx⟩)
    have hf := lowerFix hu hq had hne 1 (fun i => rfl) r.toAddMonoidHom (re 1 (one_mem _))
      (fun x i j => by
        change r (x * A i j) = r x * A i j
        rw [mul_comm x,mul_comm (r x)]
        exact r.map_smul (⟨_,ha i j⟩ : L) x)
      (fun x i => r.map_smul (⟨_,hd i⟩ : L) x)
    intro i j
    have he : r (U i j) = U i j := congrArg (fun z => z i j) hf
    rw [←he]
    exact (q (U i j)).property
  have hf := lowerFix hu hq had hne ρ hv τ.toAddMonoidHom (map_one τ)
      (fun x i j => (map_mul τ x _).trans (by rw [hs];rfl))
      (fun x i => (map_mul τ _ x).trans (by rw [ht];rfl))
  exact fun i j => congrArg (fun z => z i j) hf

set_option maxHeartbeats 3000000 in
lemma chooseCell {H : Subgroup (M E n)ˣ} (hd : DescJ.Dense H P)
    (hP : g ∈ P) (v : Fin n → ℤ) :
    ∃ a : H, OpenCell v (g*a.val).val := by
  by_contra! h
  let f := MvPolynomial.rename (fun i : IX n => (true,i)) (cellPoly v g.val)
  have e (x : (M E n)ˣ) :
      MvPolynomial.eval (ICv.coord x) f = minor v (g.val*x.val) := by
    unfold f
    rw [MvPolynomial.eval_rename]
    exact cellPoly_eval v g.val x.val
  have he : ∀ x ∈ H, MvPolynomial.eval (ICv.coord x) f = 0 := by
    intro x hx
    rw [e]
    exact Classical.byContradiction fun h' => h ⟨x,hx⟩ (minor_ne.mp h')
  have eq := hd _ he _ (P.inv_mem hP)
  rw [e,show g.val*(g⁻¹).val = 1 from g.val_inv,minor_one] at eq
  exact one_ne_zero eq

set_option maxHeartbeats 3000000 in
lemma preserveUpper {t : E} {H : Subgroup (M E n)ˣ} {x y : H} {e : Lattice r}
    (hg : SatakeLeading.upper (grade w h) g.val) (hi : SatakeLeading.upper (grade w h) g.inv)
    (hy : y.val = g * x.val * g⁻¹) (hx : SatakeSection.Upper t w h x e) :
    SatakeSection.Upper t w h y e := by
  have hu : SatakeLeading.upper (grade w h) x.val.val :=
    fun i j ne le => (hx i j le).trans (ite_eq_right ne)
  intro i j le
  rw [hy,Units.val_mul,Units.val_mul]
  change (g.val * x.val.val * g.inv) i j = _
  by_cases he : i=j
  · subst j
    have hc := diag_mul_entry hg hi i
    rw [g.val_inv,Matrix.one_apply] at hc
    simp only [ite_true] at hc
    have hi' := hx i i le_rfl
    simp only [ite_true] at hi' ⊢
    rw [diag_mul_entry (multiply_upper hg hu) hi,diag_mul_entry hg hu,
      mul_right_comm,←hc,one_mul,hi']
  rw [ite_eq_right he]
  exact multiply_upper (multiply_upper hg hu) hi i j he le
end
end InnerFlag

namespace InnerFlag
open LiuWeyl LiuWeyl.WY LiuWeyl.WN SatakeData
noncomputable section
variable {E : Type} [Field E] {n : ℕ} {v : Fin n → ℤ} {g : (M E n)ˣ}
    {U : M E n} {A : M E n} {d : Fin n → E}
open LiuWeyl.WG LiuWeyl.WC SatakeLeading
variable {B : Type} [Field B] [IsAlgClosed B]
  {G : Subgroup (M B n)ˣ} {P : Subgroup (M E n)ˣ}
  {r : ℕ} {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h : Lattice r} {S : Set (MvPolynomial (Bi n) ℤ)}

set_option maxHeartbeats 3000000 in
lemma reach [Infinite E] (mg : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (ι : B →+* E) (hg : ∀ x, x∈G ↔ ICv.good S x) (hp : ∀ x, x∈P ↔ ICv.good S x)
    {H : Subgroup (M E n)ˣ} (hdense : DescJ.Dense H P)
    (L : Subfield E) (ρ : Equiv.Perm (Fin n)) (hv : ∀ i, grade w h (ρ i) = grade w h i)
    (τ : E ≃+* E)
    (hH : ∀ x, x ∈ H ↔ x ∈ P ∧ (∀ i j, x.val i j ∈ L) ∧ ITw.sh ρ τ.toRingHom x = x)
    (z : Eˣ) (hz : z.val ∈ L) (hτ : τ z.val = z.val)
    (hinj : Function.Injective (fun i : ℤ => z.val^i))
    (α : H ≃* H) (a0 : (M E n)ˣ) (ha : ICv.good S a0)
    (he : ∀ x : H, (α x).val = a0 * x.val * a0⁻¹) :
    ∃ y : H, ∀ (t : E) (x : H) (e : Lattice r), SatakeSection.Upper t w h x e →
       SatakeSection.Upper t w h (y * α.symm x * y⁻¹) e := by
  have hle : H ≤ P := fun x hx => ((hH x).mp hx).1
  obtain ⟨a,hcell⟩ := chooseCell hdense ((hp _).mpr ha) (grade w h)
  let c := a0*a.val
  have hc : c ∈ P := P.mul_mem ((hp _).mpr ha) (hle a.property)
  have hco : co (mats P) (grade w h) := fun b =>
    ⟨diagUnit w h b, (hp _).mpr (mg.diagUnit_good S hg ι h b),rfl⟩
  obtain ⟨q,u,hq,hu,hqu,hqunit,huunit,_,hup⟩ :=
    big_cell (SatakeData.group P) hco c.val (rational_point (mats_mem hc)) c.isUnit hcell
  obtain ⟨U,hU,rfl⟩ := closed_of_good hp u huunit hup
  have hqU : High (grade w h) 0 (U.val * c.inv) := by
    rw [←hqu,mul_assoc,c.val_inv,mul_one];exact hq
  let d (i : Fin n) := (z ^ grade w h i).val
  have hdz i : d i = z.val ^ grade w h i := Units.val_zpow_eq_zpow_val _ _
  have hd i : d i ∈ L := by rw [hdz];exact L.zpow_mem hz _
  have hdt i : τ (d i) = d i := by rw [hdz,map_zpow₀,hτ]
  have hne (i j) (hl : grade w h i < grade w h j) : d i ≠ d j := by
    rw [hdz,hdz]
    exact hinj.ne hl.ne
  have hm : (diagUnit w h z) ∈ H := by
    refine (hH _).mpr ⟨(hp _).mpr (mg.diagUnit_good S hg ι h z),?_,?_⟩
    · intro i j
      change (Matrix.diagonal d) i j ∈ L
      by_cases h : i=j
      · subst j;rw [Matrix.diagonal_apply_eq];exact hd _
      rw [Matrix.diagonal_apply_ne _ h];exact zero_mem _
    · apply Units.ext
      ext i j
      rw [ITw.sh_val]
      change τ ((Matrix.diagonal d) (ρ.symm i) (ρ.symm j)) = (Matrix.diagonal d) i j
      by_cases e : i=j
      · subst j
        rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,hdt]
        unfold d
        rw [show grade w h (ρ.symm i) = grade w h i by simpa using (hv (ρ.symm i)).symm]
      rw [Matrix.diagonal_apply_ne _ (ρ.symm.injective.ne e),map_zero,Matrix.diagonal_apply_ne _ e]
  have hα (x : H) : (α.symm x).val = a0⁻¹*x.val*a0 := by
    have he' := he (α.symm x)
    rw [α.apply_symm_apply] at he'
    rw [he']
    group
  let A : H := a⁻¹ * α.symm ⟨_,hm⟩ * a
  have hA : A.val.val * c.inv = c.inv * Matrix.diagonal d := by
    have eq : A.val * c⁻¹ = c⁻¹ * diagUnit w h z := by
      change a.val⁻¹ * (α.symm _).val * a.val * (a0*a.val)⁻¹ = (a0*a.val)⁻¹ * _
      rw [hα]
      dsimp only
      group
    exact congrArg Units.val eq
  obtain ⟨_,hA₁,hA₂⟩ := (hH _).mp A.property
  have hs i j : τ (A.val.val i j) = A.val.val (ρ i) (ρ j) := by
    have e := congrArg (fun z : (M E n)ˣ => z.val (ρ i) (ρ j)) hA₂
    rw [ITw.sh_val,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at e
    exact e
  obtain ⟨hrat,hrot⟩ := descended hu hqU hA hne L ρ hv τ hA₁ hs hd hdt
  have hUH : U ∈ H := (hH _).mpr ⟨hU,hrat, Units.ext (Matrix.ext hrot)⟩
  let R := U*c⁻¹
  have hrP : R ∈ P := P.mul_mem hU (P.inv_mem hc)
  have hup' := upper_high mg hr ι hg ((hp _).mp hrP) hqU
  have hdo : High (grade w h) 0 (R⁻¹).val := by
    rw [Matrix.coe_units_inv]
    exact High.inv (show High (grade w h) 0 R.val from hqU) R.isUnit
  have hlow := upper_high mg hr ι hg ((hp _).mp (P.inv_mem hrP)) hdo
  refine ⟨⟨U,hUH⟩ * a⁻¹,?_⟩
  intro t x e hx
  apply preserveUpper hup' hlow _ hx
  change (U * a.val⁻¹) * (α.symm x).val * (U*a.val⁻¹)⁻¹ = _
  rw [hα]
  dsimp only [R,c]
  group
end
end InnerFlag

namespace InnerFlag
open SatakeSection ResearchSupport.Defs.Ramanujan TMA ITw EnvB LFD DescJ
set_option maxHeartbeats 3000000 in
lemma resolve : HSP.ResolveProp := by
  classical
  intro p hp F _ infF cf n r v fv V σ S w D h G₀ H hg mg hr ho fix hs hv hi hH t α ha
  obtain ⟨j,hj,he⟩ := ha
  have : (vanI (pts G₀)).IsPrime := primeI mg.1
  let k := TMA.B (ZMod p)
  let : Algebra (ZMod p) (TMA.B F) := ZMod.algebra _ _
  let ι' : k →ₐ[ZMod p] TMA.B F := IsAlgClosed.lift
  let ι := ι'.toRingHom
  let : Algebra (B F) (E V) := (coeV V).toAlgebra
  obtain ⟨P,hP⟩ := ICv.groupE (coeV V) S G₀ hg
  have dense := rational_dense p ho hg hs (v:=v) hv hH hP
  obtain ⟨m,g,u,τ,data⟩ := construct p (finiteOverB p) ι (v:=v) hv
  have HH (x) : x ∈ H ↔ x ∈ P ∧ (∀ i j, x.val i j ∈ Frac u) ∧
      sh (σ g) τ.toRingHom x = x := by
    rw [hH,hP]
    exact and_congr_right fun hx => data.fixed_iff hv ho hg hs hi x hx
  let : IsDiscreteValuationRing v.val := v.property
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible v.val
  have ha' : a.val ≠ 0 := fun e => ha.ne_zero (Subtype.ext e)
  have hp : 0 < v.val.valuation a.val := zero_lt_iff.mpr ((map_ne_zero v.val.valuation).mpr ha')
  have hn : v.val.valuation a.val < 1 := (v.val.valuation_lt_one_iff a).mp ha.not_isUnit
  let z := Units.mk0 (emb V a.val) ((map_ne_zero (emb V)).mpr ha')
  have hz : z.val ∈ ground (coeV V) := memEmb V _
  have hinj : Function.Injective (fun i : ℤ => z.val ^ i) := by
    intro i j hij
    change (emb V a.val) ^ i = (emb V a.val) ^ j at hij
    rw [←map_zpow₀,←map_zpow₀] at hij
    have e := congrArg v.val.valuation ((emb V).injective hij)
    rw [map_zpow₀,map_zpow₀] at e
    exact (zpow_right_inj₀ hp hn.ne).mp e
  let : Infinite (E V) := Infinite.of_injective _ (emb V).injective
  obtain ⟨y,hy⟩ := reach mg hr (coeV V) hg hP dense _ _ (fix g) τ HH z
    (data.base_le hz) (data.ground_fix hz) hinj α.toMulEquiv j hj he
  exact ⟨y,hy t⟩
end InnerFlag

set_option maxHeartbeats 3000000 in
theorem Conjectures.LanglandsBridges.V4HyperspecialSatakeIndependence : (by
  classical
  exact
    ∀ (p n r:ℕ) [Fact p.Prime]
      (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [Field k] [IsAlgClosed k] (ι:k ≃+* ℂ),
    let I:=Fin n
    let J:=Fin r
    let X:=J→ ℤ
    let M:=fun R:Type=>Matrix I I R
    let pair:=fun a b:X=>∑ i,a i * b i
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let Z:=Bool × I × I
    let coord:=fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥) ∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i))
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X × X)) (h:X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ)
      (V:P→ ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
    let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
    let desc:=fun a:M B=>(∀ i j,IsSeparable F (a i j)) ∧
      ∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc:=fun v=>closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    0 < n→ (∀ g,g∈G↔eqs g) →
    model B G w D→ model k L u (D.image Prod.swap) →
    (∀ d∈D,pair d.1 h≠0) →
    IsOpen (σ.ker:Set Γ)→ fix h →
    (∀ g:Γ,(C g↔τ g=1) ∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val) ∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i,w (σ g i)=w i)→ C g)) →
    (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
      (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t) →
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j) →
    (∀ v,(V v).comap (algebraMap F B)=v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let good:=fun v:P=>(∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      (∀ g,g∈H v↔eqs g∧g.val∈loc v) ∧
      (∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)
    (∀ v,IsOpen (K v:Set (H v)) ∧ IsCompact (K v:Set (H v))) →
    let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
    let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
    let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
    ∀ (f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
    let R:=fun (v:P) (a:H v)=>tr (RestrictedProduct.mulSingle K v a)
    N ≤ span f→ f∉N→ (∀ g∈N,∀ a,tr a g∈N)→
      (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f)) →
      (∀ J:Subgroup A,IsOpen (J:Set A)→ ∃ Y:Submodule ℂ (A→ ℂ),
        FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y) →
    ∀ v:P,good v→
        let fixed:=fun (Q:Subgroup (H v)) (y:A→ ℂ)=>∀ b∈Q,R v b y-y∈N
        let chart:=fun (Q:Subgroup (H v)) (e:H v ≃ₜ* H v)=>
          (∃ j:(M (E v))ˣ,eqs j ∧ ∀ x:H v,(e x).val=j*x.val*j⁻¹) ∧
          (∀ x:H v,x∈Q ↔ e x∈K v) ∧ (∃ y∈span f,y∉N∧fixed Q y)
        let fr:=fun g:(V v).decompositionSubgroup F =>
          ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
        let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
          (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
        let reps:=fun (Q:Subgroup (H v)) (b:H v) (S:Finset (H v)) =>
          (∀ a∈S,a∈DoubleCoset.doubleCoset b Q Q) ∧
          ∀ a:H v,a∈DoubleCoset.doubleCoset b Q Q →
            ∃! y:↥S,y.val⁻¹ * a∈Q
        let eig:=fun (Q:Subgroup (H v)) (χ:H v→ ℂ) =>
          ∀ b S,reps Q b S→ ∀ y∈span f,fixed Q y→
            (∑ a∈S,R v a y) - χ b • y∈N
        let sat:=fun (χ:H v→ ℂ) (t:E v) (z:J→ kˣ)=>
          let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
            b.val.val i j=if i=j then t ^ deg e i else 0
          (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a) ∧
          ∃ φ:H v→ ℂ,
            (∀ b e,upper b e → ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
              (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))) ∧
            ∀ b S,reps (K v) b S→ (∑ y∈S,φ y)=χ b
        (∃ Q e,chart Q e) →
        (∃ g,fr g)∧(∃ t,unif t)∧(∀ b,∃ S,reps (K v) b S)∧
        ∃ χ:H v→ ℂ,
          (∀ Q e,chart Q e→
            (∀ b,∃ S,reps Q b S) ∧
            ∀ ψ:H v→ ℂ,(eig Q ψ ↔ ∀ b,ψ b=χ (e b))) ∧
          ∃ z:J→ kˣ, (∀ t,unif t→ sat χ t z) ∧
          ∀ g,fr g→ ∀ t,unif t→ ∀ w,(sat χ t w ↔
            ∃ a:L,T u w=a.val.val * T u z * act g.val a.val.inv)) := by
  exact HSP.master Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization
    Conjectures.LanglandsBridges.V4LocalTwistedSatakeInjectivity InnerFlag.resolve
