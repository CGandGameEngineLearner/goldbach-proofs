import Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization
import Mathlib

namespace LCJ
noncomputable section
open scoped Classical

section Average
variable {H : Type} [Group H] {K : Subgroup H} {b : H} {R S : Finset H}

def reps (K : Subgroup H) (b : H) (R : Finset H) :=
  (∀ a∈R, a∈DoubleCoset.doubleCoset b K K) ∧
  ∀ a:H, a∈DoubleCoset.doubleCoset b K K → ∃! y:↥R, y.val⁻¹ * a∈K

lemma reps.card (hr : reps K b R) (hs : reps K b S) : R.card = S.card := by
  have f (x : R) := hs.2 x (hr.1 x x.property)
  have g (x : S) := hr.2 x (hs.1 x x.property)
  let e : R ≃ S := {
    toFun := fun x => (f x).exists.choose
    invFun := fun x => (g x).exists.choose
    left_inv := fun x => (g _).unique (g _).exists.choose_spec
      (by simpa using K.inv_mem (f x).exists.choose_spec)
    right_inv := fun x => (f _).unique (f _).exists.choose_spec
      (by simpa using K.inv_mem (g x).exists.choose_spec) }
  simpa using Fintype.card_congr e

lemma reps.pos (hr : reps K b R) : 0 < R.card := by
  obtain ⟨a,_⟩ := (hr.2 b (DoubleCoset.mem_doubleCoset_self K K b)).exists
  exact Finset.card_pos.mpr ⟨a,a.property⟩

lemma reps.unit (K : Subgroup H) : reps K 1 {1} := by
  constructor
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact DoubleCoset.mem_doubleCoset_self K K 1
  intro x hx
  obtain ⟨g,hg,h,hh,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  exact ⟨⟨1,Finset.mem_singleton_self _⟩,by simpa using K.mul_mem hg hh,
    fun y _ => Subtype.ext (Finset.mem_singleton.mp y.property)⟩

lemma reps.bi (hr : reps K b R) {s t : H} (hs : s ∈ K) (ht : t ∈ K) :
    reps K (s*b*t) R := by
  have hm : s*b*t ∈ DoubleCoset.doubleCoset b K K :=
    DoubleCoset.mem_doubleCoset.mpr ⟨s,hs,t,ht,rfl⟩
  unfold reps
  rw [DoubleCoset.doubleCoset_eq_of_mem hm]
  exact hr

lemma dc_transport {x : H} (hx : x ∈ DoubleCoset.doubleCoset b K K)
    (k : K) : k.val*x ∈ DoubleCoset.doubleCoset b K K := by
  obtain ⟨s,hs,t,ht,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  exact DoubleCoset.mem_doubleCoset.mpr ⟨_,K.mul_mem k.property hs,t,ht,by simp [mul_assoc]⟩

def mask (K : Subgroup H) (T : Finset H) (f : H → ℂ) (k : K) (x : H) :=
  if ∃ g∈T, x∈DoubleCoset.doubleCoset g K K then f (k.val*x) else 0

lemma maskFinite (hR : ∀ g:H, ∃ S, reps K g S) (T : Finset H) (f : H → ℂ)
    (hf : ∀ x, ∀ k∈K, f (x*k) = f x) :
    (Set.range (mask K T f)).Finite := by
  choose U hU using hR
  have has (s : K) (g : T) (x : U g) := (hU g).2 _
    (dc_transport ((hU g).1 x x.property) s)
  let κ (s : K) (g : T) (x : U g) : U g := (has s g x).exists.choose
  have code (s : K) (g : T) (x : U g) : f (s.val*x.val) = f (κ s g x).val := by
    have hh : (κ s g x).val⁻¹ * (s.val*x.val) ∈ K := (has s g x).exists.choose_spec
    simpa using hf (κ s g x).val _ hh
  have same (s t : K) (h : κ s = κ t) : mask K T f s = mask K T f t := by
    ext1 x
    unfold mask
    split
    · rename_i ha
      obtain ⟨b,hb,hx⟩ := ha
      obtain ⟨r,hr⟩ := ((hU b).2 _ hx).exists
      have e (u : K) : f (u.val*x) = f (κ u ⟨b,hb⟩ r).val := by
        have he : f (u.val*x) = f (u.val*r.val) := by
          simpa [mul_assoc] using hf (u.val*r.val) _ hr
        exact he.trans (code u ⟨b,hb⟩ r)
      rw [e,e,h]
    · rfl
  let a (z : Set.range (mask K T f)) := z.property.choose
  have inj : Function.Injective (fun z => κ (a z)) := by
    intro z w hh
    exact Subtype.ext (z.property.choose_spec.symm.trans
      ((same _ _ hh).trans w.property.choose_spec))
  exact Finite.of_injective _ inj

lemma maskShift (T : Finset H) (f : H → ℂ) (k : K) :
    ∃ e : Set.range (mask K T f) ≃ Set.range (mask K T f),
      ∀ z x, (e z).val x = z.val (k.val*x) := by
  let A := Set.range (mask K T f)
  have test (s : K) (x : H) : (∃ g∈T, s.val*x ∈ DoubleCoset.doubleCoset g K K) ↔
      ∃ g∈T, x ∈ DoubleCoset.doubleCoset g K K := by
    constructor
    · rintro ⟨g,hg,hx⟩
      exact ⟨g,hg,by simpa using dc_transport hx s⁻¹⟩
    rintro ⟨g,hg,hx⟩
    exact ⟨g,hg,dc_transport hx s⟩
  let shift (s : K) (z : A) : A := ⟨fun x => z.val (s.val*x),by
    obtain ⟨a,ha⟩ := z.property
    refine ⟨a*s,?_⟩
    funext x
    simp only [←ha,mask,Subgroup.coe_mul,mul_assoc,test]⟩
  exact ⟨⟨shift k,shift k⁻¹,
    fun z => Subtype.ext (funext fun x => by simp [shift]),
    fun z => Subtype.ext (funext fun x => by simp [shift])⟩,fun _ _ => rfl⟩


lemma uniform (hR : ∀ g:H, ∃ S, reps K g S) (R S : Finset H)
    (f : H → ℂ) (hf : ∀ x, ∀ k∈K, f (x*k) = f x)
    (d : H → ℕ) (χ : H → ℂ) (c : ℂ)
    (hd : ∀ g U, reps K g U → d g = U.card)
    (he : ∀ g U, reps K g U → ∀ k∈K, (∑ a∈U, f (k*a)) = χ g)
    (hc : ∀ k∈K, (∑ a∈R, ∑ b∈S, f (k*(a*b))) = c) :
    (∑ a∈R, ∑ b∈S, χ (a*b) / (d (a*b):ℂ)) = c := by
  let T := R.biUnion fun a => S.image (fun b => a*b)
  have Ht (a) (ha : a ∈ R) (b) (hb : b ∈ S) : a*b ∈ T :=
    Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩
  let A := Set.range (mask K T f)
  let : Fintype A := (maskFinite hR T f hf).fintype
  have : Nonempty A := ⟨⟨_,1,rfl⟩⟩
  let N : ℂ := Fintype.card A
  have hn : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let avg (g : H) := ∑ z : A, z.val g
  have hl (k : K) (g : H) : avg (k.val*g) = avg g := by
    obtain ⟨e,he⟩ := maskShift T f k
    exact Fintype.sum_equiv e _ _ (fun z => (he z g).symm)
  have hr {g a : H} (hg : g ∈ T) (ha : a ∈ DoubleCoset.doubleCoset g K K) :
      avg a = avg g := by
    obtain ⟨s,hs,t,ht,rfl⟩ := DoubleCoset.mem_doubleCoset.mp ha
    rw [←hl ⟨s,hs⟩ g]
    apply Finset.sum_congr rfl
    rintro z _
    obtain ⟨k,hk⟩ := z.property
    have hs' : s*g ∈ DoubleCoset.doubleCoset g K K :=
      dc_transport (DoubleCoset.mem_doubleCoset_self K K g) ⟨s,hs⟩
    have ht' : s*g*t ∈ DoubleCoset.doubleCoset g K K :=
      DoubleCoset.mem_doubleCoset.mpr ⟨s,hs,t,ht,rfl⟩
    change z.val (s*g*t) = z.val (s*g)
    rw [←hk,mask,mask,ite_eq_left (by exact ⟨g,hg,ht'⟩),
      ite_eq_left (by exact ⟨g,hg,hs'⟩),←mul_assoc,hf _ t ht]
  have hz (g) (hg : g ∈ T) : avg g = N * (χ g / (d g : ℂ)) := by
    obtain ⟨U,hU⟩ := hR g
    have hsum (z : A) : (∑ a∈U, z.val a) = χ g := by
      obtain ⟨k,hk⟩ := z.property
      rw [←he g U hU k k.property]
      apply Finset.sum_congr rfl
      intro a ha
      rw [←hk,mask,ite_eq_left (by exact ⟨g,hg,hU.1 _ ha⟩)]
    rw [hd _ _ hU,←mul_div_assoc]
    apply (eq_div_iff (Nat.cast_ne_zero.mpr hU.pos.ne')).mpr
    calc
      _ = ∑ _a∈U, avg g := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _ = ∑ a∈U, avg a := Finset.sum_congr rfl (fun a ha => (hr hg (hU.1 _ ha)).symm)
      _ = N * χ g := by
        unfold avg
        rw [Finset.sum_comm]
        simp only [hsum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N]
  have ht (z : A) : (∑ a∈R, ∑ b∈S, z.val (a*b)) = c := by
    obtain ⟨k,hk⟩ := z.property
    rw [←hc k k.property]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [←hk,mask,ite_eq_left (by exact ⟨a*b,Ht a ha b hb,DoubleCoset.mem_doubleCoset_self _ _ _⟩)]
  apply mul_left_cancel₀ hn
  simp only [Finset.mul_sum]
  calc
    _ = ∑ a∈R, ∑ b∈S, avg (a*b) := Finset.sum_congr rfl fun a ha =>
      Finset.sum_congr rfl fun b hb => (hz _ (Ht a ha b hb)).symm
    _ = ∑ z : A, ∑ a∈R, ∑ b∈S, z.val (a*b) := by
      unfold avg
      rw [Finset.sum_comm (s:=Finset.univ)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = N * c := by simp only [ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N]
end Average


section Character
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]
  {K : Subgroup H} {π : Representation ℂ H V}

def charOK (K : Subgroup H) (d : H → ℕ) (χ : H → ℂ) :=
    (∀ b R, reps K b R → d b=R.card) ∧ χ 1=1 ∧
    (∀ b, ∀ a∈K, ∀ c∈K, χ (a*b*c) = χ b) ∧
    (∀ a b R S, reps K a R → reps K b S →
      (∑ x∈R, ∑ y∈S, χ (x*y) / (d (x*y):ℂ)) = χ a * χ b)

lemma character (hR : ∀ g:H, ∃ S, reps K g S)
    (y:V) (χ : H → ℂ) (hy : y ≠ 0) (hfix : ∀ a∈K, π a y=y)
    (he : ∀ b R, reps K b R → (∑ a∈R, π a y) = χ b • y) : ∃ d, charOK K d χ := by
  choose T hT using fun g => hR g
  let d := fun a => (T a).card
  have hd : ∀ b S, reps K b S → d b=S.card := fun b _ h => (hT b).card h
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  let f := fun b => u (π b y)
  have hmul (a b : H) (z : V) : π (a*b) z = π a (π b z) := by rw [map_mul]; rfl
  have hf : ∀ x, ∀ k∈K, f (x*k) = f x := by
    intro x k hk
    simp only [f,hmul,hfix k hk]
  have ev (g) (U) (hU : reps K g U) (k) (hk : k ∈ K) :
      (∑ a∈U, f (k*a)) = χ g := by
    simp only [f,hmul,← map_sum,he _ _ hU,map_smul,hfix k hk,hu,smul_eq_mul,mul_one]
  refine ⟨d,hd,?_,?_,?_⟩
  · have h := ev _ _ (reps.unit K) _ K.one_mem
    simpa [f,hu] using h.symm
  · intro b a ha c hc
    exact (ev _ _ ((hT b).bi ha hc) _ K.one_mem).symm.trans (ev _ _ (hT b) _ K.one_mem)
  · intro a b R S h₁ h₂
    apply uniform hR R S f hf _ _ _ hd ev
    intro k hk
    simp only [f,hmul,←map_sum,he _ _ h₂,map_smul,smul_eq_mul,←Finset.mul_sum,he _ _ h₁,
      hfix k hk,hu,mul_one]
    exact mul_comm _ _
end Character

open scoped Classical
theorem eig {I V : Type} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) [FiniteDimensional ℂ S] (hne : ∃ x ∈ S, x ≠ 0)
    (T : I → Module.End ℂ V)
    (hs : ∀ i, ∀ x ∈ S, T i x ∈ S)
    (hc : ∀ i j, ∀ x ∈ S, T i (T j x) = T j (T i x)) :
    ∃ x ∈ S, x ≠ 0 ∧ ∃ χ : I → ℂ, ∀ i, T i x = χ i • x := by
  classical
  let P : ℕ → Prop := fun n => ∃ U : Submodule ℂ V, U ≤ S ∧
    (∃ x ∈ U, x ≠ 0) ∧ (∀ i, ∀ x ∈ U, T i x ∈ U) ∧ Module.finrank ℂ U = n
  have hP : ∃ n, P n := ⟨_, S, le_rfl, hne, hs, rfl⟩
  obtain ⟨U, hus, ⟨x, hx, hx0⟩, hu, hdim⟩ := Nat.find_spec hP
  let : FiniteDimensional ℂ U := FiniteDimensional.of_injective (Submodule.inclusion hus)
    (Submodule.inclusion_injective hus)
  let : Nontrivial U := ⟨⟨⟨x, hx⟩, 0, fun e => hx0 (congrArg Subtype.val e)⟩⟩
  have one (i : I) : ∃ z : ℂ, T i x = z • x := by
    let f : Module.End ℂ U := (T i).restrict (hu i)
    obtain ⟨z,hz⟩ := f.exists_eigenvalue
    obtain ⟨y,hy⟩ := hz.exists_hasEigenvector
    let W := U ⊓ Module.End.eigenspace (T i) z
    have hwu : W ≤ U := inf_le_left
    have hw : ∃ w ∈ W, w ≠ 0 := by
      refine ⟨y.val, ⟨y.property, Module.End.mem_eigenspace_iff.mpr ?_⟩, ?_⟩
      · exact congrArg Subtype.val hy.apply_eq_smul
      · intro h
        exact hy.2 (Subtype.ext h)
    have hstable : ∀ j, ∀ v ∈ W, T j v ∈ W := by
      intro j v hv
      refine ⟨hu j v hv.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [hc i j v (hus hv.1), Module.End.mem_eigenspace_iff.mp hv.2, map_smul]
    have hle : Module.finrank ℂ U ≤ Module.finrank ℂ W := by
      rw [hdim]
      exact Nat.find_min' hP ⟨W, hwu.trans hus, hw, hstable, rfl⟩
    have e : W = U := Submodule.eq_of_le_of_finrank_le hwu hle
    have hxw : x ∈ W := e.symm ▸ hx
    exact ⟨z, Module.End.mem_eigenspace_iff.mp hxw.2⟩
  choose χ hχ using one
  exact ⟨x, hus hx, hx0, χ, hχ⟩

section Linear
open Module
variable {I V : Type} [AddCommGroup V] [Module ℂ V]
  (S : Submodule ℂ V) [FiniteDimensional ℂ S]
  (T : I → Module.End ℂ V)
  (hs : ∀ i, ∀ x ∈ S, T i x ∈ S)
  (hc : ∀ i j, ∀ x ∈ S, T i (T j x) = T j (T i x))

include hs hc in
lemma leftEigen (hne : S ≠ ⊥) :
    ∃ (l : V →ₗ[ℂ] ℂ) (x : V), x ∈ S ∧ l x = 1 ∧ ∃ χ:I → ℂ,
      ∀ i y, y ∈ S → l (T i y) = χ i * l y := by
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let x₀ : S := ⟨_,hx⟩
  have h₀ : x₀ ≠ 0 := fun e => hx0 (congrArg Subtype.val e)
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one ℂ h₀
  let U : I → Module.End ℂ S := fun i => (T i).restrict (hs i)
  let D : I → Module.End ℂ (Module.Dual ℂ S) := fun i => (U i).dualMap
  have dh : ∃ u ∈ (⊤ : Submodule ℂ (Module.Dual ℂ S)), u ≠ 0 := by
    refine ⟨d,Submodule.mem_top,fun h => ?_⟩
    rw [h,LinearMap.zero_apply] at hd
    exact zero_ne_one hd
  have comm : ∀ i j, ∀ f ∈ (⊤ : Submodule ℂ (Module.Dual ℂ S)),
      D i (D j f) = D j (D i f) := by
    intro i j f _
    apply LinearMap.ext
    intro y
    change f (U j (U i y)) = f (U i (U j y))
    exact congrArg f (Subtype.ext (hc j i y y.property))
  obtain ⟨f,_,hf,χ,he⟩ := eig ⊤ dh D (by simp) comm
  obtain ⟨l,hl⟩ := f.exists_extend
  have val (x : S) : l x.val = f x := LinearMap.congr_fun hl x
  obtain ⟨z,hz⟩ : ∃ z:S, f z ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  refine ⟨l,(f z)⁻¹ • z.val,S.smul_mem _ z.property,?_,χ,?_⟩
  · rw [map_smul,val,smul_eq_mul,inv_mul_cancel₀ hz]
  intro i y hy
  let s : S := ⟨y,hy⟩
  change l (U i s).val = χ i * l s.val
  rw [val,val]
  exact LinearMap.congr_fun (he i) s

include hs hc in
lemma primal (l : V →ₗ[ℂ] ℂ) (x : V) (hx : x ∈ S) (hl : l x = 1)
    (χ : I → ℂ) (he : ∀ i y, y ∈ S → l (T i y) = χ i * l y) :
    ∃ y∈S, y ≠ 0 ∧ ∀ i, T i y = χ i • y := by
  let P : ℕ → Prop := fun n => ∃ U : Submodule ℂ V, U ≤ S ∧
    (∃ z ∈ U, l z ≠ 0) ∧ (∀ i, ∀ z ∈ U, T i z ∈ U) ∧ finrank ℂ U = n
  have hP : ∃ n, P n := ⟨_,S,le_rfl,⟨x,hx,hl ▸ one_ne_zero⟩,hs,rfl⟩
  obtain ⟨U,hus,⟨z,hz,hn⟩,hu,hdim⟩ := Nat.find_spec hP
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hus
  obtain ⟨y,hy,hy0,ψ,hψ⟩ := eig U ⟨z,hz,by rintro rfl; exact hn (map_zero _)⟩ T hu
    (fun i j v hv => hc i j v (hus hv))
  refine ⟨y,hus hy,hy0,fun i => ?_⟩
  suffices χ i = ψ i by rw [this,hψ]
  by_contra h
  let A : Module.End ℂ V := T i - ψ i • LinearMap.id
  have va (u) : A u = T i u - ψ i • u := rfl
  have aU : ∀ u ∈ U, A u ∈ U := fun u hu' => U.sub_mem (hu _ _ hu') (U.smul_mem _ hu')
  let W := U.map A
  have hwu : W ≤ U := Submodule.map_le_iff_le_comap.mpr (fun _ => aU _)
  have notzero : l (A z) ≠ 0 := by
    rw [va,map_sub,map_smul,he _ _ (hus hz),smul_eq_mul,←sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr h) hn
  have hw : ∀ j, ∀ w∈W, T j w ∈ W := by
    rintro j _ ⟨v,hv,rfl⟩
    exact ⟨T j v,hu _ _ hv,by rw [va,va,map_sub,map_smul,hc _ _ v (hus hv)]⟩
  have eq : W = U := by
    apply Submodule.eq_of_le_of_finrank_le hwu
    rw [hdim]
    exact Nat.find_min' hP ⟨W,hwu.trans hus,⟨_,⟨z,hz,rfl⟩,notzero⟩,hw,rfl⟩
  let B := A.restrict aU
  have sur : Function.Surjective B := by
    intro t
    have ht : t.val ∈ W := eq.symm ▸ t.property
    obtain ⟨v,hv,heq⟩ := ht
    exact ⟨⟨v,hv⟩,Subtype.ext heq⟩
  have inj := LinearMap.injective_iff_surjective.mpr sur
  have e : B ⟨y,hy⟩ = B 0 := by
    rw [map_zero]
    exact Subtype.ext (show A y = 0 by rw [va,hψ,sub_self])
  exact hy0 (congrArg Subtype.val (inj e))


include hs hc in
lemma triangle (Valid : (I → ℂ) → Prop)
    (val : ∀ y∈S,y≠0 → ∀ χ:I → ℂ,(∀ i,T i y=χ i • y) → Valid χ)
    (n : ℕ) (hn : finrank ℂ S ≤ n) :
    ∃ (m:ℕ) (e:Fin m → V), LinearIndependent ℂ e ∧
      Submodule.span ℂ (Set.range e) = S ∧
      ∀ i, ∃ χ:I → ℂ, Valid χ ∧
        ∀ b, T b (e i) - χ b • e i ∈ Submodule.span ℂ (e '' Set.Iio i) := by
  induction n using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hb : S = ⊥
    · refine ⟨0,Fin.elim0,linearIndependent_empty_type,by simp [hb],fun i => Fin.elim0 i⟩
    obtain ⟨l,x,hx,hl,χ,he⟩ := leftEigen S T hs hc hb
    obtain ⟨y,hy,hy0,hey⟩ := primal S T hs hc l x hx hl χ he
    let W := S ⊓ LinearMap.ker l
    have hws : W ≤ S := inf_le_left
    have hxW : x ∉ W := by
      intro h
      exact one_ne_zero (hl.symm.trans (LinearMap.mem_ker.mp h.2))
    have hlt : W < S := lt_of_le_not_ge hws (fun h => hxW (h hx))
    have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hws
    have hdim : finrank ℂ W < n := lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt) hn
    have hw : ∀ i, ∀ z∈W,T i z∈W := by
      intro i z hz
      exact ⟨hs _ _ hz.1,LinearMap.mem_ker.mpr (by rw [he _ _ hz.1,LinearMap.mem_ker.mp hz.2,mul_zero])⟩
    obtain ⟨m,e,hli,hspan,htri⟩ := ih _ hdim W hw (fun i j z hz => hc i j z hz.1)
      (fun z hz => val z hz.1) le_rfl
    refine ⟨m+1,Fin.snoc e x,linearIndependent_finSnoc.2 ⟨hli,by rw [hspan];exact hxW⟩,?_,?_⟩
    · rw [Fin.range_snoc]
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro z (rfl|hz)
        · exact hx
        · exact hws (by rw [←hspan]; exact Submodule.subset_span hz)
      · intro z hz
        apply Submodule.mem_span_insert'.mpr
        rw [hspan]
        exact ⟨-l z,S.add_mem hz (S.smul_mem _ hx),LinearMap.mem_ker.mpr
          (by rw [map_add,map_smul,hl,smul_eq_mul,mul_one,add_neg_cancel])⟩
    · intro i
      cases i using Fin.lastCases with
      | cast j =>
        obtain ⟨ψ,hp,ht⟩ := htri j
        refine ⟨ψ,hp,fun b => ?_⟩
        rw [Fin.snoc_castSucc]
        apply Submodule.span_mono _ (ht b)
        rintro _ ⟨k,hk,rfl⟩
        exact ⟨k.castSucc,Fin.castSucc_lt_castSucc_iff.mpr hk,by simp⟩
      | last =>
        refine ⟨χ,val y hy hy0 χ hey,fun b => ?_⟩
        rw [Fin.snoc_last]
        have hle : W ≤ Submodule.span ℂ ((Fin.snoc e x : Fin (m+1) → V) '' Set.Iio (Fin.last m)) := by
          rw [←hspan]
          apply Submodule.span_mono
          rintro _ ⟨k,rfl⟩
          exact ⟨k.castSucc,Fin.castSucc_lt_last k,by simp⟩
        apply hle
        exact ⟨S.sub_mem (hs b x hx) (S.smul_mem _ hx),LinearMap.mem_ker.mpr
          (by rw [map_sub,he _ _ hx,map_smul,smul_eq_mul,sub_self])⟩


end Linear
section Bridge

variable {H Y Z : Type} [Group H] [AddCommGroup Y] [Module ℂ Y] {K : Subgroup H}
  (π : Representation ℂ H Y)

lemma op_same {b : H} {R S : Finset H} (hr : reps K b R) (hs : reps K b S)
    (y : Y) (hy : ∀ a∈K, π a y=y) : ∑ a∈R, π a y = ∑ a∈S, π a y := by
  have f (x : R) := hs.2 x (hr.1 x x.property)
  have g (x : S) := hr.2 x (hs.1 x x.property)
  let e : R ≃ S := {
    toFun := fun x => (f x).exists.choose
    invFun := fun x => (g x).exists.choose
    left_inv := fun x => (g _).unique (g _).exists.choose_spec
      (by simpa using K.inv_mem (f x).exists.choose_spec)
    right_inv := fun x => (f _).unique (f _).exists.choose_spec
      (by simpa using K.inv_mem (g x).exists.choose_spec) }
  rw [← Finset.sum_attach R, ← Finset.sum_attach S]
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  have hh : (e a).val⁻¹ * a.val ∈ K := (f a).exists.choose_spec
  have he : π (e a).val (π ((e a).val⁻¹ * a.val) y) = π a.val y := by
    change (π (e a).val * π ((e a).val⁻¹ * a.val)) y = _
    rw [←map_mul,mul_inv_cancel_left]
  rw [hy _ hh] at he
  exact he.symm

lemma realise (point : (H → ℂ) → Z → Prop) (hR : ∀ g:H, ∃ S, reps K g S)
    (sat : ∀ d χ, charOK K d χ → ∃ z, point χ z) :
    let fixed := fun y:Y => ∀ a∈K, π a y=y
    let op := fun (R:Finset H) (y:Y) => ∑ a∈R, π a y
    (∀ y, fixed y → ∀ a b R S, reps K a R → reps K b S →
      fixed (op R y) ∧ op R (op S y) = op S (op R y)) →
    (∀ (y:Y) (χ:H → ℂ), y≠0 → fixed y →
      (∀ b R, reps K b R → op R y = χ b • y) → ∃ z, point χ z) ∧
    ∀ U:Submodule ℂ Y, FiniteDimensional ℂ U → U ≠ ⊥ →
      (∀ y∈U, fixed y ∧ ∀ b R, reps K b R → op R y∈U) →
      ∃ (m:ℕ) (e:Fin m → Y), 0 < m ∧ LinearIndependent ℂ e ∧
        Submodule.span ℂ (Set.range e)=U ∧
        ∀ i, ∃ (χ:H → ℂ) (z:Z), point χ z ∧
          ∀ b R, reps K b R →
            op R (e i) - χ b • e i ∈ Submodule.span ℂ (e '' Set.Iio i) := by
  intro fixed op comm
  have val : ∀ (y:Y) (χ:H → ℂ), y≠0 → fixed y →
      (∀ b R, reps K b R → op R y = χ b • y) → ∃ z, point χ z := by
    intro y χ hy hfix he
    obtain ⟨d,hd⟩ := character (π:=π) hR y χ hy hfix he
    exact sat _ _ hd
  refine ⟨val,?_⟩
  intro U hU hn hu
  choose A hA using fun g => hR g
  let T : H → Module.End ℂ Y := fun g => ∑ a∈A g, π a
  have app (b : H) (x : Y) : T b x = op (A b) x := by
    simp only [op,T,LinearMap.sum_apply]
  have ha : ∀ i, ∀ x ∈ U, T i x ∈ U := by
    intro i x hx
    rw [app]
    exact (hu x hx).2 _ _ (hA i)
  have hc : ∀ i j, ∀ x ∈ U, T i (T j x) = T j (T i x) := by
    intro i j x hx
    simp only [app]
    exact (comm x (hu x hx).1 _ _ _ _ (hA i) (hA j)).2
  have trace : ∀ y∈U,y≠0 → ∀ χ:H → ℂ,(∀ i,T i y=χ i • y) → ∃ z, point χ z := by
    intro y hy hy0 χ he
    refine val y χ hy0 (hu y hy).1 ?_
    intro b R h
    exact (op_same π h (hA b) y (hu y hy).1).trans ((app b y).symm.trans (he b))
  obtain ⟨m,e,hli,hspan,htri⟩ := triangle U T ha hc (fun χ => ∃ z, point χ z) trace _ le_rfl
  have hm : 0 < m := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact hn (by simpa using hspan.symm)
  refine ⟨m,e,hm,hli,hspan,?_⟩
  intro i
  obtain ⟨χ,⟨z,hz⟩,ht⟩ := htri i
  have he : e i ∈ U := by rw [←hspan]; exact Submodule.subset_span (Set.mem_range_self i)
  refine ⟨χ,z,hz,fun b R h => ?_⟩
  have eq : op R (e i) = T b (e i) :=
    (op_same π h (hA b) _ (hu _ he).1).trans (app _ _).symm
  rw [eq]
  exact ht b

end Bridge
end
end LCJ

set_option maxHeartbeats 3000000 in
theorem LCJ.satakeOfRealization (aux : (by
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
      fixed (op R y) ∧ op R (op S y) = op S (op R y)))) : (by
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
      fixed (op R y) ∧ op R (op S y) = op S (op R y)) ∧
    (∀ (y:Y) (χ:H → ℂ), y≠0 → fixed y →
      (∀ b R, reps b R → op R y = χ b • y) → ∃ z, point χ z) ∧
    ∀ U:Submodule ℂ Y, FiniteDimensional ℂ U → U ≠ ⊥ →
      (∀ y∈U, fixed y ∧ ∀ b R, reps b R → op R y∈U) →
      ∃ (m:ℕ) (e:Fin m → Y), 0 < m ∧ LinearIndependent ℂ e ∧
        Submodule.span ℂ (Set.range e)=U ∧
        ∀ i, ∃ (χ:H → ℂ) (z:J → kˣ), point χ z ∧
          ∀ b R, reps b R →
            op R (e i) - χ b • e i ∈ Submodule.span ℂ (e '' Set.Iio i)) := by
  classical
  intro p n r hp F k fF ch fk alg ι v dvr res I J X M pair ev T Z coord pin model B Γ q
    S w u D h G L V σ τ E O inc desc loc act C eqs deg pos fix simple
    hn hg mg ml hd ho fh hσ pL pG hv hi H K base unif upper norm reps hH hK point
  obtain ⟨h1,hR,h3,hs,hcomm⟩ :=
    aux p n r F k ι v S w u D h G L V σ τ hn hg mg ml hd ho fh hσ pL pG hv hi H K hH hK
  refine ⟨h1,hR,h3,hs,?_⟩
  intro Y hY hM π fixed op
  refine ⟨hcomm Y π, ?_⟩
  apply LCJ.realise (K:=K) π point hR _ (hcomm Y π)
  rintro d χ ⟨hr,hu,hb,hm⟩
  exact hs d χ hr hu hb hm

set_option maxHeartbeats 3000000 in
theorem Conjectures.LanglandsBridges.V4LocalSphericalSatakeSurjectivity : (by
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
      fixed (op R y) ∧ op R (op S y) = op S (op R y)) ∧
    (∀ (y:Y) (χ:H → ℂ), y≠0 → fixed y →
      (∀ b R, reps b R → op R y = χ b • y) → ∃ z, point χ z) ∧
    ∀ U:Submodule ℂ Y, FiniteDimensional ℂ U → U ≠ ⊥ →
      (∀ y∈U, fixed y ∧ ∀ b R, reps b R → op R y∈U) →
      ∃ (m:ℕ) (e:Fin m → Y), 0 < m ∧ LinearIndependent ℂ e ∧
        Submodule.span ℂ (Set.range e)=U ∧
        ∀ i, ∃ (χ:H → ℂ) (z:J → kˣ), point χ z ∧
          ∀ b R, reps b R →
            op R (e i) - χ b • e i ∈ Submodule.span ℂ (e '' Set.Iio i)) := by
  exact LCJ.satakeOfRealization Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization
