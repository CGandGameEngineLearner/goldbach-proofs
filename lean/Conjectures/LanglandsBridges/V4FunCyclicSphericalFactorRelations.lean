import Mathlib
namespace CF
variable {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
lemma step (ρ : Representation ℂ G W) (v : W) (p : Module.End ℂ W)
    (nv : v ≠ 0) (h : ∀ a, ∃ c : ℂ, p (ρ a v) = c • v)
    (det : ∀ x, (∀ a, p (ρ a x) = 0) → x = 0)
    {n : ℕ} (g : Fin n → G) (B : Fin n → Module.End ℂ W) (d : Fin n → ℂ)
    (comm : ∀ j a w, ρ a (B j w) = B j (ρ a w))
    (pc : ∀ j w, p (B j w) = B j (p w)) :
    ((∑ j,d j • B j (ρ (g j) v)) = 0 ↔
      ∀ l : Module.Dual ℂ W, (∑ j,(d j*l (ρ (g j) v)) • B j v) = 0) := by
  classical
  choose c hc using h
  have e (a : G) (j : Fin n) :
      p (ρ a (ρ (g j) v)) = c (a*g j) • v := by
    rw [← Module.End.mul_apply (ρ a),← map_mul,hc]
  have s (a : G) :
      p (ρ a (∑ j,d j • B j (ρ (g j) v))) = ∑ j,(d j*c (a*g j)) • B j v := by
    simp only [map_sum,map_smul,comm,pc,e,mul_smul]
  constructor
  · intro z l
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro q
    have ex : (∑ j, (d j * q (B j v)) • ρ (g j) v) = 0 := by
      apply det
      intro a
      have t := congrArg q (s a)
      simp only [z,map_zero,map_sum,map_smul,smul_eq_mul] at t
      rw [map_sum,map_sum]
      simp only [map_smul,e,smul_smul,← Finset.sum_smul]
      have e' : ∑ j, d j * q (B j v) * c (a*g j) = 0 := by
        rw [t]
        apply Finset.sum_congr rfl
        intro i _;ring
      rw [e',zero_smul]
    have t := congrArg l ex
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at t ⊢
    rw [← t]
    apply Finset.sum_congr rfl
    intro i _;ring
  intro z
  apply det
  intro a
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem (show v ∉ (⊥ : Submodule ℂ W) from fun h => nv ((Submodule.mem_bot ℂ).mp h))
  let q := (f v)⁻¹ • f
  have hq : q v = 1 := inv_mul_cancel₀ hf
  have t := z (q.comp (p.comp (ρ a)))
  simp only [LinearMap.comp_apply,e,map_smul,hq,smul_eq_mul,mul_one] at t
  rw [s,t]
end CF




/- Adapted from DanusSmoothCompactAverage, liyian2 5c2955835b, Apache-2.0. -/

namespace SmoothCompactAverage

variable {K V W : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

private noncomputable def mean {s : Set V} (h : s.Finite) : V :=
  (h.toFinset.card : ℂ)⁻¹ • ∑ y ∈ h.toFinset, y

private theorem move (ρ : Representation ℂ K V) (x : V)
    (h : (Set.range fun g : K => ρ g x).Finite) (g : K) {y : V}
    (hy : y ∈ h.toFinset) : ρ g y ∈ h.toFinset := by
  obtain ⟨k, rfl⟩ := h.mem_toFinset.mp hy
  exact h.mem_toFinset.mpr ⟨g * k, by simp only [map_mul, mul_apply_eq_comp]⟩

/-- The fibers over an orbit are translates of the fiber over its base point. -/
private theorem map_mean (σ : Representation ℂ K W) (ρ : Representation ℂ K V)
    (x : W) (f : W →ₗ[ℂ] V) (hf : ∀ g z, f (σ g z) = ρ g (f z))
    (hs : (Set.range fun g : K => σ g x).Finite)
    (ht : (Set.range fun g : K => ρ g (f x)).Finite) :
    f (mean hs) = mean ht := by
  classical
  let s := hs.toFinset
  let t := ht.toFinset
  let F := fun y => s.filter fun z => f z = y
  let n := (F (f x)).card
  have hm : ∀ z ∈ s, f z ∈ t := by
    intro z hz
    obtain ⟨g, rfl⟩ := hs.mem_toFinset.mp hz
    exact ht.mem_toFinset.mpr ⟨g, (hf g x).symm⟩
  have cardF : ∀ y ∈ t, (F y).card = n := by
    intro y hy
    obtain ⟨g, rfl⟩ := ht.mem_toFinset.mp hy
    symm
    refine Finset.card_nbij' (σ g) (σ g⁻¹) ?_ ?_
      (fun z _ => σ.inv_self_apply g z) (fun z _ => σ.self_inv_apply g z)
    · intro z hz
      obtain ⟨hzs, he⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨move σ x hs g hzs, by rw [hf, he]⟩
    · intro z hz
      obtain ⟨hzs, he⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨move σ x hs g⁻¹ hzs, by rw [hf, he, ρ.inv_self_apply]⟩
  have hn : (n : ℂ) ≠ 0 := by
    have hn' : 0 < n := Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr ⟨1, by simp⟩, rfl⟩⟩
    exact_mod_cast hn'.ne'
  have hc : s.card = n * t.card := by
    calc
      s.card = ∑ y ∈ t, (F y).card := Finset.card_eq_sum_card_fiberwise (f := f) hm
      _ = ∑ _y ∈ t, n := Finset.sum_congr rfl cardF
      _ = n * t.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hsum : ∑ z ∈ s, f z = (n : ℂ) • ∑ y ∈ t, y := by
    rw [← Finset.sum_fiberwise_of_maps_to' hm (fun y => y), Finset.smul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_const, Nat.cast_smul_eq_nsmul, cardF y hy]
  unfold mean
  rw [map_smul, map_sum, hsum, hc, Nat.cast_mul, smul_smul, mul_inv_rev,
    inv_mul_cancel_right₀ hn]

-- Average both coordinates and their sum over the same orbit of pairs.
private theorem mean_add [TopologicalSpace K] [CompactSpace K] (ρ : Representation ℂ K V)
    (hloc : ∀ x : V, IsLocallyConstant (fun g : K => ρ g x))
    (H : ∀ x : V, (Set.range fun g : K => ρ g x).Finite)
    (x y : V) : mean (H (x + y)) = mean (H x) + mean (H y) := by
  let a := LinearMap.fst ℂ V V
  let b := LinearMap.snd ℂ V V
  have hxy : (Set.range fun g : K => ρ.prod ρ g (x, y)).Finite :=
    ((hloc x).prodMk (hloc y)).range_finite
  have ha := map_mean (ρ.prod ρ) ρ (x, y) a (fun _ _ => rfl) hxy (H x)
  have hb := map_mean (ρ.prod ρ) ρ (x, y) b (fun _ _ => rfl) hxy (H y)
  have hab := map_mean (ρ.prod ρ) ρ (x, y) (a + b)
    (fun g z => (map_add (ρ g) z.1 z.2).symm) hxy (H (x + y))
  exact hab.symm.trans (congrArg₂ (· + ·) ha hb)

private theorem mean_smul (ρ : Representation ℂ K V)
    (H : ∀ x : V, (Set.range fun g : K => ρ g x).Finite)
    (c : ℂ) (x : V) : mean (H (c • x)) = c • mean (H x) := by
  let f : Module.End ℂ V := c • (LinearMap.id : Module.End ℂ V)
  have hf : ∀ (g : K) (z : V), f (ρ g z) = ρ g (f z) := fun g z =>
    (map_smul (ρ g) c z).symm
  exact (map_mean ρ ρ x f hf (H x) (H (c • x))).symm

end SmoothCompactAverage

open SmoothCompactAverage

theorem Conjectures.LanglandsBridges.DanusSmoothCompactAverage : (by
  classical
  exact
    ∀ (K V : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
      [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V),
      (∀ x : V, IsLocallyConstant (fun g : K => ρ g x)) →
      let O := fun x => Set.range (fun g : K => ρ g x)
      (∀ x, (O x).Finite) ∧
      ∃ p : Module.End ℂ V, p * p = p ∧
        (∀ x, ∀ h : (O x).Finite,
          p x = ((h.toFinset.card : ℂ)⁻¹) • ∑ y ∈ h.toFinset, y) ∧
        (∀ g, p * ρ g = p ∧ ρ g * p = p) ∧
        (∀ x, p x = x ↔ ∀ g, ρ g x = x) ∧
        (∀ x, p x ∈ Submodule.span ℂ (O x)) ∧
        ∀ T : Module.End ℂ V, (∀ g, Commute T (ρ g)) → Commute T p) := by
  classical
  intro K V _ _ _ _ _ _ ρ hloc
  let O := fun x : V => Set.range (fun g : K => ρ g x)
  have H : ∀ x, (O x).Finite := fun x => (hloc x).range_finite
  let p : Module.End ℂ V :=
    { toFun := fun x => mean (H x)
      map_add' := mean_add ρ hloc H
      map_smul' := mean_smul ρ H }
  have hleft (g : K) (x : V) : ρ g (p x) = p x := by
    change ρ g (mean (H x)) = mean (H x)
    unfold mean
    rw [map_smul, map_sum]
    congr 1
    exact Finset.sum_nbij' (ρ g) (ρ g⁻¹)
      (fun _ hy => move ρ x (H x) g hy) (fun _ hy => move ρ x (H x) g⁻¹ hy)
      (fun y _ => ρ.inv_self_apply g y) (fun y _ => ρ.self_inv_apply g y)
      (fun _ _ => rfl)
  have hright (g : K) (x : V) : p (ρ g x) = p x := by
    have he : (H (ρ g x)).toFinset = (H x).toFinset := by
      ext y
      rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k * g, by simp only [map_mul, mul_apply_eq_comp]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k * g⁻¹, by simp only [map_mul, mul_apply_eq_comp, ρ.inv_self_apply]⟩
    change mean (H (ρ g x)) = mean (H x)
    unfold mean
    rw [he]
  have hfixed (x : V) : p x = x ↔ ∀ g, ρ g x = x := by
    constructor
    · intro hx g
      simpa only [hx] using hleft g x
    · intro hx
      have he : (H x).toFinset = {x} := by
        ext y
        rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨g, rfl⟩
          exact hx g
        · rintro rfl
          exact ⟨1, hx 1⟩
      change mean (H x) = x
      simp [mean, he]
  refine ⟨H, p, ?_, fun _ _ => rfl, ?_, hfixed, ?_, ?_⟩
  · exact LinearMap.ext fun x => (hfixed (p x)).mpr fun g => hleft g x
  · exact fun g => ⟨LinearMap.ext (hright g), LinearMap.ext (hleft g)⟩
  · intro x
    change mean (H x) ∈ Submodule.span ℂ (O x)
    unfold mean
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y hy =>
      Submodule.subset_span ((H x).mem_toFinset.mp hy))
  · intro T hT
    exact LinearMap.ext fun x => map_mean ρ ρ x T
      (fun g z => LinearMap.congr_fun (hT g).eq z) (H x) (H (T x))

theorem CF.avg {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [AddCommGroup V] [Module ℂ V] (K : Subgroup G) (ρ : Representation ℂ G V)
    (hc : IsCompact (K : Set G)) (hs : ∀ x, IsLocallyConstant (fun g => ρ g x)) :
    ∃ p : Module.End ℂ V, (∀ x, (∀ k ∈ K, ρ k x=x) → p x=x) ∧
    (∀ k ∈ K, ∀ x, p (ρ k x)=p x) ∧
    (∀ T : Module.End ℂ V, (∀ k ∈ K, ∀ x, T (ρ k x)=ρ k (T x)) → ∀ x, p (T x)=T (p x)) ∧
    (∀ x, p x ∈ Submodule.span ℂ (Set.range (fun g => ρ g x))) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let σ : Representation ℂ K V := ρ.comp K.subtype
  obtain ⟨_,p,_,_,hp,hf,hm,ht⟩ := Conjectures.LanglandsBridges.DanusSmoothCompactAverage K V σ
    (fun x => fun S => ((hs x) S).preimage continuous_subtype_val)
  refine ⟨p,fun x h => (hf x).mpr (fun k => h k k.property),?_,?_,?_⟩
  · exact fun k hk x => LinearMap.congr_fun (hp ⟨k,hk⟩).1 x
  · intro T h x
    exact LinearMap.congr_fun (ht T (fun k => LinearMap.ext (h k k.property))).eq.symm x
  · intro x
    apply Submodule.span_mono _ (hm x)
    rintro _ ⟨k,rfl⟩
    exact ⟨k.val,rfl⟩


namespace CF
theorem core {A V : Type} [Group A] [TopologicalSpace A]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ A V) (x : V)
    (hl : ∀ z : V, IsLocallyConstant (fun g => ρ g z)) (hx : x ≠ 0)
    (hcy : Submodule.span ℂ (Set.range fun g => ρ g x) = ⊤) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ A W) (q : V →ₗ[ℂ] W),
      Function.Surjective q ∧ (∀ g z, q (ρ g z) = τ g (q z)) ∧
      (∀ z : W, IsLocallyConstant (fun g => τ g z)) ∧
      (∀ z : W, z ≠ 0 → Submodule.span ℂ (Set.range fun g => τ g z) = ⊤) ∧ q x ≠ 0 := by
  classical
  let S := {L : Submodule ℂ V | x ∉ L ∧ ∀ g z, z ∈ L → ρ g z ∈ L}
  have cond : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c h hc y hy
    have mem (z : V) := Submodule.mem_sSup_of_directed (z := z) ⟨y,hy⟩ hc.directedOn
    refine ⟨sSup c,⟨?_,?_⟩,fun _ hz => le_sSup hz⟩
    · intro hx'
      obtain ⟨z,hz,hxz⟩ := (mem _).mp hx'
      exact (h hz).1 hxz
    · intro g v hv
      obtain ⟨z,hz,hzv⟩ := (mem _).mp hv
      exact (mem _).mpr ⟨z,hz,(h hz).2 g v hzv⟩
  obtain ⟨N,_,⟨hn,hs⟩,maxN⟩ := zorn_le_nonempty₀ S cond ⊥
    ⟨by simpa using hx,fun g z hz => by change z = 0 at hz; simp [hz]⟩
  let q := N.mkQ
  have hq : Function.Surjective q := N.mkQ_surjective
  let τ : Representation ℂ A (V ⧸ N) :=
    { toFun := fun g => N.mapQ N (ρ g) (fun z hz => hs g z hz)
      map_one' := by
        apply LinearMap.ext
        intro y
        obtain ⟨z,rfl⟩ := hq y
        change q (ρ 1 z) = q z
        rw [map_one,Module.End.one_apply]
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro y
        obtain ⟨z,rfl⟩ := hq y
        change q (ρ (g*h) z) = q (ρ g (ρ h z))
        rw [map_mul,Module.End.mul_apply] }
  have eq (g z) : q (ρ g z) = τ g (q z) := rfl
  have hk (z) : q z = 0 ↔ z ∈ N := Submodule.Quotient.mk_eq_zero N
  refine ⟨V ⧸ N,inferInstance,inferInstance,τ,q,hq,eq,?_,?_,fun h => hn ((hk _).mp h)⟩
  · intro y
    obtain ⟨z,rfl⟩ := hq y
    exact fun s => hl z (q ⁻¹' s)
  intro z hz
  let L := Submodule.span ℂ (Set.range fun g => τ g z)
  have stab (g : A) (v) (hv : v ∈ L) : τ g v ∈ L := by
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,rfl⟩ := hy
      exact Submodule.subset_span ⟨g*a,by simp [map_mul,Module.End.mul_apply]⟩
    | zero => simp
    | add _ _ _ _ a b => rw [map_add]; exact L.add_mem a b
    | smul _ _ _ a => rw [map_smul]; exact L.smul_mem _ a
  have mem : q x ∈ L := by
    by_contra h
    have H : L.comap q ≤ N := maxN (show L.comap q ∈ S from ⟨h,fun g v hv => by
      change q (ρ g v) ∈ L
      rw [eq]
      exact stab g _ hv⟩) (fun v hv => by
        change q v ∈ L
        rw [(hk _).mpr hv]
        exact L.zero_mem)
    obtain ⟨v,rfl⟩ := hq z
    apply hz
    exact (hk _).mpr (H (show q v ∈ L from Submodule.subset_span ⟨1,by simp⟩))
  have all : (⊤ : Submodule ℂ V) ≤ L.comap q := by
    rw [←hcy]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g,rfl⟩
    exact stab g _ mem
  apply top_unique
  intro w _
  obtain ⟨v,rfl⟩ := hq w
  exact all (Submodule.mem_top (R := ℂ) (x := v))
end CF

namespace CF
theorem lift {A V W : Type} [Group A] [TopologicalSpace A]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ A V) (τ : Representation ℂ A W) (q : V →ₗ[ℂ] W)
    (hl : ∀ z : V, IsLocallyConstant (fun g => ρ g z))
    (hq : Function.Surjective q) (eq : ∀ g z, q (ρ g z) = τ g (q z))
    (J : Subgroup A) (hJ : IsCompact (J : Set A)) (w : W) (hw : ∀ a ∈ J, τ a w = w) :
    ∃ z : V, q z = w ∧ ∀ a ∈ J, ρ a z = z := by
  classical
  obtain ⟨v,hv⟩ := hq w
  haveI : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let f := fun j : J => ρ j.val v
  have hf : IsLocallyConstant f := fun s => (hl v s).preimage continuous_subtype_val
  let S := hf.range_finite.toFinset
  have hs (y) : y ∈ S ↔ ∃ j : J, f j = y := Set.Finite.mem_toFinset _
  have ne : S.Nonempty := ⟨f 1,(hs _).mpr ⟨1,rfl⟩⟩
  have nc : (S.card:ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ne).ne'
  refine ⟨(S.card:ℂ)⁻¹ • (∑ y ∈ S, y),?_,?_⟩
  · rw [map_smul,map_sum]
    have H : ∀ y ∈ S, q y = w := by
      intro y hy
      obtain ⟨j,rfl⟩ := (hs _).mp hy
      rw [show q (f j) = τ j.val (q v) from eq _ _,hv,hw j.val j.property]
    rw [Finset.sum_congr rfl H,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ nc]
  intro a ha
  rw [map_smul,map_sum]
  congr 1
  have h (b : A) (hb : b ∈ J) (y) (hy : y ∈ S) : ρ b y ∈ S := by
    obtain ⟨j,rfl⟩ := (hs _).mp hy
    exact (hs _).mpr ⟨⟨b,hb⟩*j,by simp [f]⟩
  refine Finset.sum_bij' (fun y _ => ρ a y) (fun y _ => ρ a⁻¹ y)
    (fun _ hy => h _ ha _ hy) (fun _ hy => h _ (J.inv_mem ha) _ hy) ?_ ?_ (fun _ _ => rfl)
  · intro y _; rw [←Module.End.mul_apply,←map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  · intro y _; rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
end CF

set_option maxHeartbeats 900000 in
theorem CF.quot : (by
  classical
  exact
    ∀ (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set I)
      (V : Type) [AddCommGroup V] [Module ℂ V],
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    let loc := fun (i : I) (g : G i) => RestrictedProduct.mulSingle K i g
    let good := fun a : A => (∀ i ∈ U, a i ∈ K i) ∧ (∀ i ∉ U, a i = 1)
    let reps := fun (i : I) (h : G i) (n : ℕ) (g : Fin n → G i) =>
      (∀ a, a ∈ DoubleCoset.doubleCoset h (K i) (K i) ↔ ∃ j, (g j)⁻¹ * a ∈ K i) ∧
      ∀ j k, (g j)⁻¹ * g k ∈ K i → j = k
    ∀ (ρ : Representation ℂ A V) (x : V) (c : ∀ i, G i → ℂ),
    (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
    (∀ z : V, IsLocallyConstant (fun g => ρ g z)) →
    x ≠ 0 → Submodule.span ℂ (Set.range fun g => ρ g x) = ⊤ →
    (∀ i ∈ U, ∀ k ∈ K i, ρ (loc i k) x = x) →
    (∀ i ∈ U, ∀ h : G i, ∃ (n : ℕ) (g : Fin n → G i),
      reps i h n g ∧ (∑ j, ρ (loc i (g j)) x) = c i h • x) →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ A W) (q : V →ₗ[ℂ] W),
    let y := q x
    let L := fun (i : I) (w : W) => Submodule.span ℂ (Set.range fun g : G i => τ (loc i g) w)
    let fixed := fun (i : I) (w : W) => ∀ k ∈ K i, τ (loc i k) w = w
    Function.Surjective q ∧ (∀ g z, q (ρ g z) = τ g (q z)) ∧
    (∀ z : W, IsLocallyConstant (fun g => τ g z)) ∧
    (∀ z : W, z ≠ 0 → Submodule.span ℂ (Set.range fun g => τ g z) = ⊤) ∧
    y ≠ 0 ∧ (∀ a, good a → τ a y = y) ∧
    (∀ J : Subgroup A, IsCompact (J : Set A) → ∀ w : W, (∀ a ∈ J, τ a w = w) →
      ∃ z : V, q z = w ∧ ∀ a ∈ J, ρ a z = z)) := by
  classical
  intro I G _ _ _ _ K U V _ _ A loc good reps ρ x c hK hl hx hcy hf he
  obtain ⟨W,_,_,τ,q,hq,hτ,hlτ,hcyτ,hxτ⟩ := CF.core ρ x hl hx hcy
  refine ⟨W,inferInstance,inferInstance,τ,q,?_⟩
  intro y L fixed
  refine ⟨hq,hτ,hlτ,hcyτ,hxτ,?_,CF.lift ρ τ q hl hq hτ⟩
  intro a ha
  let P := RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) Filter.cofinite
  have hP : Continuous P := RestrictedProduct.isEmbedding_structureMap.continuous
  have hfin (S : Finset I) (w : A) (h : good w) (hw : ∀ i ∉ S, w i = 1) : ρ w x = x := by
    induction S using Finset.induction_on generalizing w with
    | empty =>
      have : w = 1 := by ext i;exact hw i (by simp)
      simp [this]
    | @insert i S hi ih =>
      by_cases hu : i ∈ U
      · let b := loc i (w i)
        let z := w * b⁻¹
        have hb : b i = w i := RestrictedProduct.mulSingle_eq_same K i _
        have hn (j : I) (hj : j ≠ i) : z j = w j := by
          have e : b j = 1 := RestrictedProduct.mulSingle_eq_of_ne K _ hj
          change w j * (b j)⁻¹ = w j
          rw [e,inv_one,mul_one]
        have hz : z i = 1 := by
          change w i * (b i)⁻¹ = 1
          rw [hb,mul_inv_cancel]
        have hzg : good z := by
          constructor
          · intro j hj
            by_cases hji : j=i
            · subst j;rw [hz];exact (K _).one_mem
            rw [hn _ hji];exact h.1 j hj
          · intro j hj
            rw [hn _ (by rintro rfl;contradiction),h.2 j hj]
        have hzs : ∀ j ∉ S, z j = 1 := by
          intro j hj
          by_cases hji : j=i
          · subst j;exact hz
          rw [hn _ hji,hw j (by simp [hji,hj])]
        calc
          ρ w x = ρ (z*b) x := by simp [z]
          _ = x := by rw [map_mul,Module.End.mul_apply,show ρ b x = x from hf i hu _ (h.1 i hu),ih _ hzg hzs]
      · exact ih _ h fun j hj => by
          by_cases e : j=i
          · subst j;exact h.2 i hu
          exact hw _ (by simp [e,hj])
  let v (i : I) : K i := ⟨a i,by
    by_cases hi : i ∈ U
    · exact ha.1 i hi
    rw [ha.2 i hi];exact (K i).one_mem⟩
  have hv : P v = a := by ext; rfl
  have hmem : P ⁻¹' ((fun g => ρ g x) ⁻¹' {ρ a x}) ∈ nhds v :=
    ((hl x {ρ a x}).preimage hP).mem_nhds (by change ρ (P v) x = ρ a x;rw [hv])
  simp only [nhds_pi,Filter.mem_pi'] at hmem
  obtain ⟨S,t,ht,hs⟩ := hmem
  let z := fun i => if i ∈ S then v i else 1
  have hzt : ρ (P z) x = ρ a x := hs (show z ∈ Set.pi (↑S) t from fun i hi => by
    rw [show z i = v i from if_pos hi]; exact mem_of_mem_nhds (ht i))
  have hz (i : I) : P z i = if i ∈ S then a i else 1 := by
    change (z i).val = _
    simp [z,v,apply_ite Subtype.val]
  have hzg : good (P z) := by
    constructor
    · exact fun i _ => (z i).property
    · intro i hi;rw [hz,ha.2 i hi,ite_self]
  change τ a (q x) = q x
  rw [←hτ,←hzt,hfin S (P z) hzg (fun i hi => by rw [hz,if_neg hi])]

theorem CF.smooth (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
    (K : ∀ i, Subgroup (G i)) (W : Type) [AddCommGroup W] [Module ℂ W] : (by
  classical
  exact
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    let loc := fun (i : I) (g : G i) => RestrictedProduct.mulSingle K i g
    ∀ (τ : Representation ℂ A W), (∀ z, IsLocallyConstant (fun g => τ g z)) →
      ∀ i, ∀ x, IsLocallyConstant (fun g : G i => τ (loc i g) x)) := by
  classical
  intro A loc τ hs i x
  let S := ({i} : Set I)ᶜ
  have hS : Filter.cofinite ≤ Filter.principal S := Filter.le_principal_iff.mpr (by
    rw [Filter.mem_cofinite]; simp [S])
  let L : G i → RestrictedProduct G (fun j => (K j : Set (G j))) (Filter.principal S) :=
    fun g => ⟨Pi.mulSingle i g,by
      rw [Filter.eventually_principal]
      intro j hj
      have e : j ≠ i := hj
      simp [Pi.mulSingle_eq_of_ne e]⟩
  have cl : Continuous L := by
    apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
    intro j
    change Continuous (fun g : G i => Pi.mulSingle i g j)
    by_cases e : j = i
    · subst j; simp only [Pi.mulSingle_eq_same]; exact continuous_id
    · simp [Pi.mulSingle_eq_of_ne e]; exact continuous_const
  have h : Continuous (loc i) := (RestrictedProduct.continuous_inclusion hS).comp cl
  exact (hs x).comp_continuous h


theorem CF.double {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (K : Subgroup G) (ρ : Representation ℂ G W) (v : W) (c : G → ℂ) (p : Module.End ℂ W)
    (hv : ∀ k ∈ K, ρ k v = v) (hp : p v = v)
    (hk : ∀ k ∈ K, ∀ x, p (ρ k x) = p x) :
    let reps := fun (h : G) (n : ℕ) (g : Fin n → G) =>
      (∀ a, a ∈ DoubleCoset.doubleCoset h K K ↔ ∃ j, (g j)⁻¹ * a ∈ K) ∧
      ∀ j k, (g j)⁻¹ * g k ∈ K → j = k
    (∀ h, ∃ n g, reps h n g ∧ (∑ j, ρ (g j) v) = c h • v) →
    (∀ a, ∃ z : ℂ, p (ρ a v) = z • v) ∧
    (∀ h n g, reps h n g → (∑ j, ρ (g j) v) = c h • v) := by
  classical
  intro reps hs
  have inside {h : G} {n : ℕ} {g : Fin n → G} (hg : reps h n g) (j : Fin n) :
      g j ∈ DoubleCoset.doubleCoset h K K :=
    (hg.1 _).mpr ⟨j,by simp⟩
  constructor
  · intro a
    obtain ⟨n,g,hg,he⟩ := hs a
    obtain ⟨j,_⟩ := (hg.1 a).mp (DoubleCoset.mem_doubleCoset_self K K a)
    have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos j))
    have hd (i : Fin n) : p (ρ (g i) v) = p (ρ a v) := by
      obtain ⟨l,hl,r,hr,e⟩ := DoubleCoset.mem_doubleCoset.mp (inside hg i)
      rw [e,map_mul,Module.End.mul_apply,hv _ hr,map_mul,Module.End.mul_apply,hk _ hl]
    have eq := congrArg p he
    rw [map_sum,Finset.sum_congr rfl (fun i _ => hd i),Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,map_smul,hp] at eq
    refine ⟨(n:ℂ)⁻¹*c a,?_⟩
    rw [mul_smul,← eq,inv_smul_smul₀ hn]
  · intro h n g hg
    obtain ⟨m,r,hr,e⟩ := hs h
    choose u hu using fun i => (hr.1 _).mp (inside hg i)
    choose t ht using fun j => (hg.1 _).mp (inside hr j)
    have back (i) : t (u i) = i := by
      apply hg.2
      simpa [mul_assoc] using K.mul_mem (ht (u i)) (hu i)
    have rev (j) : u (t j) = j := by
      apply hr.2
      simpa [mul_assoc] using K.mul_mem (hu (t j)) (ht j)
    refine Eq.trans (Finset.sum_nbij' u t (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _) (fun i _ => back i) (fun j _ => rev j) ?_) e
    intro i _
    have hfix := congrArg (ρ (r (u i))) (hv _ (hu i))
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left] at hfix
    exact hfix

namespace CF
variable {A G W : Type} [Group A] [Group G] [AddCommGroup W] [Module ℂ W]
def span (ρ : Representation ℂ G W) (v : W) := Submodule.span ℂ (Set.range fun g => ρ g v)
set_option maxHeartbeats 850000 in
lemma localCore (τ : Representation ℂ A W) (ρ : Representation ℂ G W) (v : W) (p : Module.End ℂ W)
    (nv : v ≠ 0) (irr : ∀ x, x≠0 → span τ x = ⊤) (pv : p v=v)
    (decomp : ∀ a : A, ∃ (B : Module.End ℂ W) (g : G), (∀ h w, ρ h (B w) = B (ρ h w)) ∧
      (∀ w, p (B w) = B (p w)) ∧ ∀ w, τ a w = B (ρ g w))
    (h : ∀ a, ∃ c : ℂ, p (ρ a v) = c • v)
    (hp : ∀ x,p x ∈ span ρ x) :
    (∀ x, (∀ a, p (ρ a x) = 0) → x = 0) ∧
    (∀ x ∈ span ρ v, x ≠ 0 → span ρ x = span ρ v) ∧
    (∀ x ∈ span ρ v, p x = x → ∃ c : ℂ,x = c • v) ∧
    ∀ (n : ℕ) (g : Fin n → G) (c : ℂ), (∑ j,ρ (g j) v) = c • v →
      ∀ w, p w = w → (∑ j,ρ (g j) w) = c • w := by

  classical
  have self (x : W) : x ∈ span ρ x :=
    Submodule.subset_span ⟨1,by simp⟩
  have act (x y : W) (hy : y ∈ span ρ x) (a : G) : ρ a y ∈ span ρ x := by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨g,rfl⟩ := hz
      exact Submodule.subset_span ⟨a*g,by simp [map_mul,Module.End.mul_apply]⟩
    | zero => rw [map_zero];exact (span ρ x).zero_mem
    | add _ _ _ _ u w => rw [map_add];exact (span ρ x).add_mem u w
    | smul c _ _ u => rw [map_smul];exact (span ρ x).smul_mem c u
  have le (x y : W) (hy : y ∈ span ρ x) : span ρ y ≤ span ρ x := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact act x y hy a
  have det (x : W) (hx : ∀ a, p (ρ a x) = 0) : x = 0 := by
    by_contra he
    have h0 : span τ x ≤ LinearMap.ker p := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      obtain ⟨B,g,_,pc,e⟩ := decomp a
      apply LinearMap.mem_ker.mpr
      simp only [e,pc,hx,map_zero]
    rw [irr x he] at h0
    exact nv (pv.symm.trans (LinearMap.mem_ker.mp (h0 (Submodule.mem_top))))
  have line (x : W) (hx : x ∈ span ρ v) : ∃ c : ℂ, p x = c • v := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,rfl⟩ := hy
      exact h a
    | zero => exact ⟨0,by rw [map_zero,zero_smul]⟩
    | add _ _ _ _ u w =>
      obtain ⟨a,ha⟩ := u
      obtain ⟨b,hb⟩ := w
      exact ⟨a+b,by rw [map_add,ha,hb,add_smul]⟩
    | smul c _ _ u =>
      obtain ⟨a,ha⟩ := u
      exact ⟨c*a,by rw [map_smul,ha,mul_smul]⟩
  refine ⟨det,?_,?_,?_⟩
  · intro x hx nx
    apply le_antisymm (le v x hx)
    apply le x v
    obtain ⟨a,ha⟩ := not_forall.mp (show ¬ ∀ a, p (ρ a x) = 0 from fun h => nx (det x h))
    obtain ⟨c,hc⟩ := line _ (act _ _ hx a)
    have nc : c ≠ 0 := fun he => ha (by rw [hc,he,zero_smul])
    have hv := le x _ (act x x (self x) a) (hp (ρ a x))
    rw [hc] at hv
    simpa only [inv_smul_smul₀ nc] using (span ρ x).smul_mem c⁻¹ hv
  · intro x hx he
    obtain ⟨c,hc⟩ := line _ hx
    exact ⟨c,he.symm.trans hc⟩
  intro n g c hc w hw
  have allw (u : W) (hu : u ∈ span τ v) :
      (∑ j,ρ (g j) (p u)) = c • p u := by
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a,rfl⟩ := hz
      obtain ⟨B,l,comm,pc,e⟩ := decomp a
      obtain ⟨r,hr⟩ := h l
      simp only [e,pc,hr,comm,← map_sum,← map_smul]
      rw [Finset.sum_congr rfl (fun j _ => (ρ (g j)).map_smul r v),← Finset.smul_sum,hc,smul_comm]
    | zero => simp
    | add _ _ _ _ h1 h2 =>
      simp only [map_add,Finset.sum_add_distrib,h1,h2,smul_add]
    | smul r _ _ h1 =>
      simp only [map_smul,← Finset.smul_sum,h1]
      exact smul_comm r c _
  simpa only [hw] using allw w (by rw [irr v nv];trivial)
end CF


namespace CF
set_option maxHeartbeats 1000000 in
theorem many : (by
  classical
  exact
    ∀ (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set I)
      (W : Type) [AddCommGroup W] [Module ℂ W],
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    let loc := fun (i : I) (g : G i) => RestrictedProduct.mulSingle K i g
    let good := fun a : A => (∀ i ∈ U, a i ∈ K i) ∧ (∀ i ∉ U, a i = 1)
    ∀ (τ : Representation ℂ A W) (y : W),
    (∀ a, good a → τ a y=y) →
    (∀ i ∈ U, ∀ (n : ℕ) (a : Fin n → A) (d : Fin n → ℂ),
      ((∑ j,d j • τ (a j) y)=0 ↔ ∀ l : Module.Dual ℂ W,
        (∑ j,(d j*l (τ (loc i (a j i)) y)) • τ (a j * (loc i (a j i))⁻¹) y)=0)) →
    ∀ (S : Finset I)(n : ℕ) (a b : Fin n → A) (d : Fin n → ℂ),
      (↑S : Set I) ⊆ U →
      (∀ j i, i ∈ U → i ∉ S → a j i ∈ K i) →
      (∀ j i, i ∈ U → b j i = 1) → (∀ j i, i ∉ U → b j i = a j i) →
      ((∑ j, d j • τ (a j) y) = 0 ↔
        ∀ l : (I → (W →ₗ[ℂ] ℂ)),
          (∑ j, (d j * ∏ i ∈ S, l i (τ (loc i (a j i)) y)) • τ (b j) y) = 0)) := by
  classical
  intro I G _ _ _ _ K U W _ _ A loc good τ y hgood step S
  induction S using Finset.induction_on with
  | empty =>
    intro n a b d su ha hb hab
    have e (j : Fin n) : τ (a j) y = τ (b j) y := by
      have g : good ((b j)⁻¹ * a j) := by
        constructor
        · intro i hi
          change (b j i)⁻¹ * a j i ∈ K i
          rw [hb j i hi,inv_one,one_mul]
          exact ha j i hi (by simp)
        intro i hi
        change (b j i)⁻¹ * a j i = 1
        rw [hab j i hi,inv_mul_cancel]
      calc
        _ = τ (b j * ((b j)⁻¹ * a j)) y := by rw [mul_inv_cancel_left]
        _ = _ := by rw [map_mul,Module.End.mul_apply,hgood _ g]
    simp only [e,Finset.prod_empty,mul_one]
    exact ⟨fun h _ => h, fun h => h 0⟩
  | @insert i S hi ih =>
    intro n a b d su ha hb hab
    have ui : i ∈ U := su (Finset.mem_insert_self _ _)
    let a' : Fin n → A := fun j => a j * (loc i (a j i))⁻¹
    have away (j : Fin n) (k : I) (e : k ≠ i) : a' j k = a j k := by
      change a j k * ((loc i (a j i)) k)⁻¹ = a j k
      rw [show loc i (a j i) k = 1 from RestrictedProduct.mulSingle_eq_of_ne K _ e,inv_one,mul_one]
    have ok (j : Fin n) (k : I) (u : k ∈ U) (h : k ∉ S) : a' j k ∈ K k := by
      by_cases e : k=i
      · subst k
        change a j i * ((loc i (a j i)) i)⁻¹ ∈ K i
        rw [show loc i (a j i) i = a j i from RestrictedProduct.mulSingle_eq_same K i _,mul_inv_cancel]
        exact (K i).one_mem
      rw [away j k e]
      exact ha j k u (by simp [e,h])
    let d' := fun (l : Module.Dual ℂ W) (j : Fin n) => d j * l (τ (loc i (a j i)) y)
    have aux (l : Module.Dual ℂ W) := ih n a' b (d' l)
      (fun k hk => su (Finset.mem_insert_of_mem hk)) ok hb
      (fun j k h => (hab j k h).trans (away j k (by rintro rfl; contradiction)).symm)
    have pr (l : I → Module.Dual ℂ W) (j : Fin n) :
        (∏ k ∈ S, l k (τ (loc k (a' j k)) y)) =
        ∏ k ∈ S, l k (τ (loc k (a j k)) y) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [away j k (by rintro rfl;contradiction)]
    rw [step i ui n a d]
    constructor
    · intro h l
      have e := (aux (l i)).mp (h (l i)) l
      simpa only [pr,Finset.prod_insert hi,d',mul_assoc] using e
    intro h l
    apply (aux l).mpr
    intro r
    have e := h (Function.update r i l)
    have rr (j : Fin n) : (∏ k ∈ S, Function.update r i l k (τ (loc k (a j k)) y)) =
        ∏ k ∈ S, r k (τ (loc k (a j k)) y) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [Function.update_of_ne (show k≠i by rintro rfl;contradiction)]
    simpa only [pr,Finset.prod_insert hi,Function.update_self,rr,d',mul_assoc] using e
end CF

theorem Conjectures.LanglandsBridges.V4FunCyclicSphericalFactorRelations : (by
  classical
  exact
    ∀ (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set I)
      (V : Type) [AddCommGroup V] [Module ℂ V],
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    let loc := fun (i : I) (g : G i) => RestrictedProduct.mulSingle K i g
    let good := fun a : A => (∀ i ∈ U, a i ∈ K i) ∧ (∀ i ∉ U, a i = 1)
    let reps := fun (i : I) (h : G i) (n : ℕ) (g : Fin n → G i) =>
      (∀ a, a ∈ DoubleCoset.doubleCoset h (K i) (K i) ↔ ∃ j, (g j)⁻¹ * a ∈ K i) ∧
      ∀ j k, (g j)⁻¹ * g k ∈ K i → j = k
    ∀ (ρ : Representation ℂ A V) (x : V) (c : ∀ i, G i → ℂ),
    (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
    (∀ z : V, IsLocallyConstant (fun g => ρ g z)) →
    x ≠ 0 → Submodule.span ℂ (Set.range fun g => ρ g x) = ⊤ →
    (∀ i ∈ U, ∀ k ∈ K i, ρ (loc i k) x = x) →
    (∀ i ∈ U, ∀ h : G i, ∃ (n : ℕ) (g : Fin n → G i),
      reps i h n g ∧ (∑ j, ρ (loc i (g j)) x) = c i h • x) →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ A W) (q : V →ₗ[ℂ] W),
    let y := q x
    let L := fun (i : I) (w : W) => Submodule.span ℂ (Set.range fun g : G i => τ (loc i g) w)
    let fixed := fun (i : I) (w : W) => ∀ k ∈ K i, τ (loc i k) w = w
    Function.Surjective q ∧ (∀ g z, q (ρ g z) = τ g (q z)) ∧
    (∀ z : W, IsLocallyConstant (fun g => τ g z)) ∧
    (∀ z : W, z ≠ 0 → Submodule.span ℂ (Set.range fun g => τ g z) = ⊤) ∧
    y ≠ 0 ∧ (∀ a, good a → τ a y = y) ∧
    (∀ J : Subgroup A, IsCompact (J : Set A) → ∀ w : W, (∀ a ∈ J, τ a w = w) →
      ∃ z : V, q z = w ∧ ∀ a ∈ J, ρ a z = z) ∧
    (∀ i ∈ U, (∀ w ∈ L i y, w ≠ 0 → L i w = L i y) ∧
      (∀ w ∈ L i y, fixed i w ↔ ∃ a : ℂ, w = a • y) ∧
      ∀ h n g, reps i h n g → ∀ w : W, fixed i w →
        (∑ j, τ (loc i (g j)) w) = c i h • w) ∧
    ∀ (S : Finset I) (n : ℕ) (a b : Fin n → A) (d : Fin n → ℂ),
      (↑S : Set I) ⊆ U →
      (∀ j i, i ∈ U → i ∉ S → a j i ∈ K i) →
      (∀ j i, i ∈ U → b j i = 1) → (∀ j i, i ∉ U → b j i = a j i) →
      ((∑ j, d j • τ (a j) y) = 0 ↔
        ∀ l : (I → (W →ₗ[ℂ] ℂ)),
          (∑ j, (d j * ∏ i ∈ S, l i (τ (loc i (a j i)) y)) • τ (b j) y) = 0)) := by
  classical
  intro I G _ _ _ _ K U V _ _ A loc good reps ρ x c hK hs nx hx hk hc
  obtain ⟨W,addW,modW,τ,q,sur,eq,locc,irr,ny,gy,lift⟩ :=
    CF.quot I G K U V ρ x c hK hs nx hx hk hc
  refine ⟨W,addW,modW,τ,q,?_⟩
  intro y L fixed
  have ss (i : I) (z : G i) : loc i z i = z := RestrictedProduct.mulSingle_eq_same K i z
  have sn (i j : I) (z : G i) (h : j ≠ i) : loc i z j = 1 :=
    RestrictedProduct.mulSingle_eq_of_ne K z h
  have ml (i : I) (u v : G i) : loc i (u*v) = loc i u * loc i v :=
    map_mul (RestrictedProduct.mulSingleMonoidHom K i) u v
  have central (b : A) i (d : b i = 1) (g : G i) : b * loc i g = loc i g * b := by
    apply RestrictedProduct.ext
    intro j
    change b j * loc i g j = loc i g j * b j
    by_cases e : j = i
    · subst j;rw [d,one_mul,mul_one]
    rw [sn i j g e,mul_one,one_mul]
  let R (i : I) : Representation ℂ (G i) W := τ.comp (RestrictedProduct.mulSingleMonoidHom K i)
  let cut (i : I) (a : A) := a * (loc i (a i))⁻¹
  have cut1 (i : I) (a : A) : cut i a i = 1 := by
    change a i * (loc i (a i) i)⁻¹ = 1
    rw [ss,mul_inv_cancel]
  have eqc (i : I) (a : A) (g : G i) (w : W) :
      R i g (τ (cut i a) w) = τ (cut i a) (R i g w) := by
    change τ (loc i g) (τ (cut i a) w) = τ (cut i a) (τ (loc i g) w)
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,central _ i (cut1 i a)]
  have eqt (i : I) (a : A) (w : W) : τ a w = τ (cut i a) (R i (a i) w) := by
    change τ a w = τ (cut i a) (τ (loc i (a i)) w)
    rw [← Module.End.mul_apply,← map_mul]
    simp [cut]
  have data (i : I) (hi : i ∈ U) :
      (∀ w ∈ L i y, w ≠ 0 → L i w = L i y) ∧
      (∀ w ∈ L i y, fixed i w ↔ ∃ a : ℂ, w = a • y) ∧
      (∀ h n g, reps i h n g → ∀ w : W, fixed i w →
        (∑ j, τ (loc i (g j)) w) = c i h • w) ∧
      ∀ (n : ℕ) (a : Fin n → A) (d : Fin n → ℂ),
        ((∑ j,d j • τ (a j) y)=0 ↔ ∀ l:Module.Dual ℂ W,
          (∑ j,(d j*l (τ (loc i (a j i)) y)) • τ (cut i (a j)) y)=0) := by
    obtain ⟨p,pf,pk,pc,pl⟩ := CF.avg (K i) (R i) (hK i).2 (CF.smooth I G K W τ locc i)
    have fy (k : G i) (h : k ∈ K i) : R i k y = y := by
      change τ (loc i k) (q x) = q x
      rw [← eq,hk i hi k h]
    have py := pf y fy
    have rel (h : G i) : ∃ n g, reps i h n g ∧ (∑ j,R i (g j) y) = c i h • y := by
      obtain ⟨n,g,hg,he⟩ := hc i hi h
      refine ⟨n,g,hg,?_⟩
      have e := congrArg q he
      simp only [map_sum,map_smul,eq] at e
      exact e
    obtain ⟨hv,hall⟩ := CF.double (K i) (R i) y (c i) p fy py pk rel
    have co (a : A) := pc (τ (cut i a)) (fun k _ w => (eqc i a k w).symm)
    obtain ⟨det,ir,sc,sp⟩ := CF.localCore τ (R i) y p ny irr py
      (fun a => ⟨τ (cut i a),a i,eqc i a,co a,eqt i a⟩) hv pl
    refine ⟨ir,?_,?_,?_⟩
    · intro w hw
      refine ⟨fun h => sc _ hw (pf w h),?_⟩
      rintro ⟨a,rfl⟩ k h
      rw [map_smul,show τ (loc i k) y = y from fy k h]
    · intro h n g hg w hw
      exact sp n g _ (hall h n g hg) w (pf w hw)
    intro n a d
    have z := CF.step (R i) y p ny hv det (fun j => a j i) (fun j => τ (cut i (a j))) d
      (fun j => eqc i (a j)) (fun j => co (a j))
    have e : (∑ j,d j • τ (a j) y) =
        ∑ j,d j • τ (cut i (a j)) (R i (a j i) y) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (d j • ·) (eqt i (a j) y)
    rw [e]
    exact z
  exact ⟨sur,eq,locc,irr,ny,gy,lift,fun i h => ⟨(data i h).1,(data i h).2.1,(data i h).2.2.1⟩,
    CF.many I G K U W τ y gy (fun i h => (data i h).2.2.2)⟩
