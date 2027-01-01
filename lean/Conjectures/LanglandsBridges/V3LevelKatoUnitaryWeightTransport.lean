import Mathlib

namespace KatoFlag
open Module
variable {X V : Type} [CommGroup X] [AddCommGroup V] [Module ℂ V]
variable (a : Representation ℂ X V)

def invS (P : Submodule ℂ V) := ∀ x, ∀ v ∈ P, a x v ∈ P
def wt (c : X →* ℂˣ) (v : V) := ∀ x, a x v = (c x : ℂ) • v
def rel (P : Submodule ℂ V) (c : X →* ℂˣ) (v : V) :=
  ∀ x, a x v - (c x : ℂ) • v ∈ P
inductive Flag (L : Set (X →* ℂˣ)) : Submodule ℂ V → Prop
| nil : Flag L ⊥
| step {P c v} : Flag L P → c ∈ L → rel a P c v → Flag L (P ⊔ ℂ ∙ v)

variable {a} {L M : Set (X →* ℂˣ)} {P Q : Submodule ℂ V}
lemma splitV {v u : V} (h : u ∈ P ⊔ ℂ ∙ v) : ∃ b : ℂ, u - b • v ∈ P := by
  obtain ⟨p,hp,w,hw,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨b, by simpa using hp⟩

lemma Flag.stab (h : Flag a L P) : invS a P := by
  induction h with
  | nil => intro x v hv; simp_all
  | @step P c v _ _ hr ih =>
    intro x u hu
    obtain ⟨b,hb⟩ := splitV hu
    have hv : v ∈ P ⊔ ℂ ∙ v := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have hx : a x v ∈ P ⊔ ℂ ∙ v := by
      simpa using (P ⊔ ℂ ∙ v).add_mem (Submodule.mem_sup_left (hr x))
        ((P ⊔ ℂ ∙ v).smul_mem (c x : ℂ) hv)
    simpa [map_sub, map_smul] using (P ⊔ ℂ ∙ v).add_mem (Submodule.mem_sup_left (ih x _ hb))
      ((P ⊔ ℂ ∙ v).smul_mem b hx)

lemma Flag.find (h : Flag a L P) (hq : invS a Q) (hn : ∃ u ∈ P, u ∈ Q ∧ u ≠ 0) :
    ∃ c ∈ L, ∃ u ∈ Q, u ≠ 0 ∧ wt a c u := by
  induction h with
  | nil => simp at hn
  | @step P c v hp hc hr ih =>
    by_cases he : ∃ u ∈ P, u ∈ Q ∧ u ≠ 0
    · exact ih he
    obtain ⟨u,hu,huq,hne⟩ := hn
    obtain ⟨b,hb⟩ := splitV hu
    refine ⟨c,hc,u,huq,hne,fun x => sub_eq_zero.mp ?_⟩
    by_contra hnz
    apply he
    refine ⟨_,?_,Q.sub_mem (hq x u huq) (Q.smul_mem (c x : ℂ) huq),hnz⟩
    have hs := hp.stab x _ hb
    convert P.add_mem (P.sub_mem hs (P.smul_mem (c x : ℂ) hb)) (P.smul_mem b (hr x)) using 1
    simp only [map_sub,map_smul]; module

lemma Flag.contains {c : X →* ℂˣ} {u : V} (h : Flag a L P) (hu : u ∈ P)
    (hn : u ≠ 0) (hw : wt a c u) : c ∈ L := by
  induction h with
  | nil => simp_all
  | @step P d v hp hd hr ih =>
    by_cases he : u ∈ P
    · exact ih he
    obtain ⟨b,hb⟩ := splitV hu
    suffices c = d by rwa [this]
    ext x
    by_contra hx
    have hm : ((c x : ℂ) - (d x : ℂ)) • u ∈ P := by
      convert P.add_mem (P.sub_mem (hp.stab x _ hb) (P.smul_mem (d x : ℂ) hb))
        (P.smul_mem b (hr x)) using 1
      simp only [map_sub,map_smul,hw x]; module
    exact he (by simpa [smul_smul, sub_ne_zero.mpr hx] using P.smul_mem ((c x : ℂ) - (d x : ℂ))⁻¹ hm)

lemma Flag.push (h : Flag a L P) (hq : Flag a M Q) (f : Module.End ℂ V)
    (hf : ∀ R ≤ P, ∀ c ∈ L, ∀ v ∈ P, rel a R c v → ∃ d ∈ M, rel a (Q ⊔ R.map f) d (f v)) :
    Flag a M (Q ⊔ P.map f) := by
  induction h with
  | nil => simpa using hq
  | @step P c v hp hc hr ih =>
    have hv : v ∈ P ⊔ ℂ ∙ v := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    obtain ⟨d,hd,hr'⟩ := hf P le_sup_left c hc v hv hr
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, ← sup_assoc]
    exact .step (ih (fun R hR e he u hu => hf R (hR.trans le_sup_left) e he u (Submodule.mem_sup_left hu))) hd hr'

lemma Flag.join (h : Flag a L P) (hq : Flag a M Q) (hl : L ⊆ M) : Flag a M (Q ⊔ P) := by
  simpa using h.push hq (LinearMap.id : Module.End ℂ V) (by
    intro R _ c hc v _ hr
    refine ⟨c,hl hc,fun x => Submodule.mem_sup_right ?_⟩
    exact ⟨_,hr x,rfl⟩)

variable [FiniteDimensional ℂ V]

lemma imageDim {f : Module.End ℂ V} (hf : Function.Injective f) (R : Submodule ℂ V) :
    finrank ℂ (R.map f) = finrank ℂ R := by
  exact (Submodule.equivMapOfInjective f hf R).finrank_eq.symm

lemma lineIn {z : V} (hz : z ∈ P) : ℂ ∙ z ≤ P := by
  intro u hu
  obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hu
  exact P.smul_mem k hz

lemma combine (h : Flag a L P) (g : Flag a M Q) (hd : Disjoint L M) :
    finrank ℂ (P ⊔ Q : Submodule ℂ V) = finrank ℂ P + finrank ℂ Q := by
  have hz : P ⊓ Q = ⊥ := by
    by_contra hn
    obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    obtain ⟨c,hc,u,hu,hu0,hw⟩ := h.find (Q := P ⊓ Q)
      (fun x y hy => ⟨h.stab x y hy.1,g.stab x y hy.2⟩) ⟨v,hv.1,hv,hne⟩
    exact Set.disjoint_left.mp hd hc (g.contains hu.2 hu0 hw)
  have e := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [hz] at e
  simpa using e

lemma bound {U : Submodule ℂ V} (F : Finset (X →* ℂˣ)) (n : ℕ)
    (h : ∀ c ∈ F, ∃ P ≤ U, Flag a {c} P ∧ n ≤ finrank ℂ P) :
    ∃ P ≤ U, Flag a (↑F) P ∧ F.card * n ≤ finrank ℂ P := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨⊥,bot_le,.nil,by simp⟩
  | @insert c F hc ih =>
    obtain ⟨P,hP,hp,hn⟩ := h c (by simp)
    obtain ⟨Q,hQ,hq,hm⟩ := ih fun d hd => h d (by simp [hd])
    refine ⟨P ⊔ Q,sup_le hP hQ,hq.join ?_ (by simp),?_⟩
    · simpa using hp.join (Q := ⊥) (M := ↑(insert c F : Finset _)) .nil (by simp)
    · rw [combine hp hq (by simp [hc]),Finset.card_insert_of_notMem hc,add_mul,one_mul]
      omega

lemma square (A B T : Module.End ℂ V) (q : ℂ) (h : B * A = 1)
    (ht : T*T = (q-1) • T + q • 1)
    (hd : (T*(1-B)-(q-1) • 1)*A = B*(T*(1-B)-(q-1) • 1)) (hab : A*B = 1) :
    (T*(1-B)-(q-1) • 1)*(T*(1-B)-(q-1) • 1) = (q • 1-A)*(q • 1-B) := by
  let E := T*(1-B)-(q-1) • (1 : Module.End ℂ V)
  have he : (1-B)*E = E*(1-A) := by rw [sub_mul,mul_sub E 1 A,one_mul,mul_one,hd]
  change (T*(1-B)-(q-1) • 1)*E = _
  rw [sub_mul,mul_assoc,he,← mul_assoc,smul_mul_assoc,one_mul]
  unfold E
  rw [mul_sub T,← mul_assoc,ht]
  simp only [add_mul,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,
    mul_assoc,h,hab,smul_sub,smul_smul]
  module

end KatoFlag
open KatoFlag Module

theorem Conjectures.LanglandsBridges.V3LevelKatoUnitaryWeightTransport : (by
  classical
  exact
    ∀ (X W S V : Type) [CommGroup X] [Group W] [Finite W]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (r : W →* MulAut X) (s : S → W) (α : S → X)
      (t : X →* ℂˣ) (q : ℕ) (θ : Representation ℂ X V)
      (T : S → Module.End ℂ V) (J : Finset S),
    let O := Set.range fun w : W => t.comp (r w).toMonoidHom
    let D := fun i => T i * (1 - θ (α i)⁻¹) - ((q : ℂ) - 1) • (1 : Module.End ℂ V)
    let stable := fun U : Submodule ℂ V =>
      (∀ x, ∀ u ∈ U, θ x u ∈ U) ∧ (∀ i, ∀ u ∈ U, T i u ∈ U)
    let weight := fun (χ : X →* ℂˣ) (v : V) => ∀ x, θ x v = (χ x : ℂ) • v
    1 < q → Subgroup.closure (Set.range s) = ⊤ →
    (∀ i, s i * s i = 1) → (∀ i, r (s i) (α i) = (α i)⁻¹) →
    (∀ x, ‖(t x : ℂ)‖ = 1) →
    (∀ i, T i * T i = ((q : ℂ) - 1) • T i + (q : ℂ) • (1 : Module.End ℂ V)) →
    (∀ i, T i * θ (α i) - θ (α i)⁻¹ * T i = ((q : ℂ) - 1) • (θ (α i) + 1)) →
    (∀ i x, (T i * θ x - θ (r (s i) x) * T i) * (1 - θ (α i)⁻¹) =
      ((q : ℂ) - 1) • (θ x - θ (r (s i) x))) →
    (∀ i x, ∃ c : X →₀ ℂ, T i * θ x - θ (r (s i) x) * T i =
      c.sum (fun y a => a • θ y)) →
    (∀ i ∈ J, t (α i) = 1) →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Commute (θ (α i)) (T j)) →
    (∃ v : V, v ≠ 0 ∧ weight t v ∧ ∀ U, stable U → v ∈ U → U = ⊤) →
    (∀ i, Function.Bijective (D i) ∧
      (∀ x, D i * θ x = θ (r (s i) x) * D i) ∧
      D i * D i = ((q : ℂ) • (1 : Module.End ℂ V) - θ (α i)) *
        ((q : ℂ) • (1 : Module.End ℂ V) - θ (α i)⁻¹)) ∧
    (∀ U : Submodule ℂ V, stable U → U ≠ ⊥ →
      (∀ χ ∈ O, ∃ u ∈ U, u ≠ 0 ∧ weight χ u) ∧
      Set.ncard O * 2 ^ J.card ≤ Module.finrank ℂ U) ∧
    (Module.finrank ℂ V = Set.ncard O * 2 ^ J.card →
      ∀ U : Submodule ℂ V, stable U → U ≠ ⊥ → U = ⊤)) := by
  classical
  intro X W S V _ _ _ _ _ _ r s α t q θ T J O D stable weight hq hg hs ha ht hT hA hB hC hJ hcomm hv
  obtain ⟨v,hv0,hw,hcy⟩ := hv
  let tr := fun (c : X →* ℂˣ) (w : W) => c.comp (r w).toMonoidHom
  have tr1 (c) : tr c 1 = c := by ext x; simp [tr]
  have trm (c) (w z : W) : tr (tr c w) z = tr c (w*z) := by
    simp only [tr,map_mul]; rfl
  have ho : t ∈ O := ⟨1,tr1 t⟩
  have hinv (i : S) (x : X) : r (s i) (r (s i) x) = x := by
    change (r (s i) * r (s i)) x = _
    rw [← map_mul,hs,map_one]; rfl
  have hc (x y : X) : θ x * θ y = θ y * θ x := by rw [← map_mul,mul_comm,map_mul]
  have moveT (i : S) (P : Submodule ℂ V) (hp : invS θ P) (u : V) (hu : u ∈ P) (x : X) :
      T i (θ (r (s i) x) u) - θ x (T i u) ∈ P := by
    obtain ⟨c,he⟩ := hC i (r (s i) x)
    rw [hinv] at he
    change (T i * θ (r (s i) x) - θ x * T i) u ∈ P
    rw [he,Finsupp.sum,LinearMap.sum_apply]
    exact P.sum_mem fun y _ => P.smul_mem _ (hp y u hu)
  have grow (i : S) (P : Submodule ℂ V) (L : Set (X →* ℂˣ)) (hp : KatoFlag.Flag θ L P)
      (hl : ∀ c ∈ L, tr c (s i) ∈ L) : KatoFlag.Flag θ L (P ⊔ P.map (T i)) := by
    apply hp.push hp
    intro R _ c hcl u hu hr
    refine ⟨_,hl c hcl,fun x => ?_⟩
    have hh := (P ⊔ R.map (T i)).sub_mem (Submodule.mem_sup_right
      (show T i _ ∈ R.map (T i) from ⟨_,hr (r (s i) x),rfl⟩))
      (Submodule.mem_sup_left (moveT i P hp.stab u hu x))
    change θ x (T i u) - (c (r (s i) x) : ℂ) • T i u ∈ _
    rw [map_sub,map_smul] at hh
    convert hh using 1; abel
  have base (c : X →* ℂˣ) (u : V) (hu : weight c u) (L : Set (X →* ℂˣ)) (hl : c ∈ L) :
      KatoFlag.Flag θ L (ℂ ∙ u) := by
    simpa using KatoFlag.Flag.step (a := θ) (v := u) .nil hl (fun x => by simp [hu x])
  have topflag : KatoFlag.Flag θ O ⊤ := by
    let p := fun n : ℕ => ∃ P : Submodule ℂ V, KatoFlag.Flag θ O P ∧ v ∈ P ∧ finrank ℂ P = n
    let F := (Finset.range (finrank ℂ V + 1)).filter p
    have mem (R : Submodule ℂ V) (hr : KatoFlag.Flag θ O R) (hvR : v ∈ R) : finrank ℂ R ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le R.finrank_le),R,hr,hvR,rfl⟩
    have fn : F.Nonempty := ⟨_,mem _ (base t v hw O ho) (Submodule.mem_span_singleton_self _)⟩
    obtain ⟨P,hp,hvp,hm⟩ := (Finset.mem_filter.mp (F.max'_mem fn)).2
    have he : P = ⊤ := by
      apply hcy P _ hvp
      refine ⟨hp.stab,fun i u hu => ?_⟩
      have hgg := grow i P O hp (by rintro _ ⟨w,rfl⟩; exact ⟨_,(trm t w (s i)).symm⟩)
      have hl : finrank ℂ (P ⊔ P.map (T i) : Submodule ℂ V) ≤ finrank ℂ P := by
        rw [hm]
        exact F.le_max' _ (mem _ hgg (Submodule.mem_sup_left hvp))
      have eq := Submodule.eq_of_le_of_finrank_le (show P ≤ P ⊔ P.map (T i) from le_sup_left) hl
      exact eq.ge (Submodule.mem_sup_right ⟨u,hu,rfl⟩)
    rwa [he] at hp
  have hqR : 1 < (q : ℝ) := by exact_mod_cast hq
  have hqC : (q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.ne')
  have inj (x : X) : Function.Injective ((q : ℂ) • (1 : Module.End ℂ V) - θ x) := by
    let f := (q : ℂ) • (1 : Module.End ℂ V) - θ x
    apply LinearMap.ker_eq_bot.mp
    by_contra hn
    obtain ⟨u,hu,hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have hk : invS θ (LinearMap.ker f) := by
      intro y z hz
      change f z = 0 at hz
      change f (θ y z) = 0
      have e : f * θ y = θ y * f := by simp [f,sub_mul,mul_sub,hc x y]
      rw [← Module.End.mul_apply,e,Module.End.mul_apply,hz,map_zero]
    obtain ⟨_,⟨w,rfl⟩,z,hz,hz0,hzw⟩ := topflag.find hk ⟨u,Submodule.mem_top,hu,hu0⟩
    change (q : ℂ) • z - θ x z = 0 at hz
    rw [hzw x,← sub_smul] at hz
    have eq : (q : ℂ) = (t (r w x) : ℂ) := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hz0)
    have en := congrArg norm eq
    rw [ht,Complex.norm_natCast] at en
    exact hqR.ne en.symm
  have inter (i x) : D i * θ x = θ (r (s i) x) * D i := by
    have e : (1 - θ (α i)⁻¹) * θ x = θ x * (1 - θ (α i)⁻¹) := by
      rw [sub_mul,mul_sub,one_mul,mul_one,hc]
    dsimp only [D]
    rw [sub_mul,mul_assoc,e,← mul_assoc,mul_sub (θ (r (s i) x)),← mul_assoc (θ (r (s i) x)),smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    have hh := hB i x
    rw [sub_mul,smul_sub] at hh
    exact sub_eq_sub_iff_sub_eq_sub.mp hh
  have sq (i) : D i * D i = ((q : ℂ) • (1 : Module.End ℂ V) - θ (α i)) *
      ((q : ℂ) • (1 : Module.End ℂ V) - θ (α i)⁻¹) := by
    refine KatoFlag.square (θ (α i)) (θ (α i)⁻¹) (T i) q ?_ (hT i) ?_ ?_
    · rw [← map_mul,inv_mul_cancel,map_one]
    · simpa only [ha] using inter i (α i)
    · rw [← map_mul,mul_inv_cancel,map_one]
  have di (i) : Function.Injective (D i) := by
    have hi : Function.Injective (D i * D i) := by rw [sq]; exact (inj _).comp (inj _)
    exact fun _ _ e => hi (congrArg (D i) e)
  refine ⟨fun i => ⟨⟨di i,LinearMap.injective_iff_surjective.mp (di i)⟩,inter i,sq i⟩,?_⟩
  suffices H : ∀ U : Submodule ℂ V, stable U → U ≠ ⊥ →
      (∀ χ ∈ O, ∃ u ∈ U, u ≠ 0 ∧ weight χ u) ∧ Set.ncard O * 2 ^ J.card ≤ finrank ℂ U by
    exact ⟨H,fun e U hu hn => Submodule.eq_top_of_finrank_eq (le_antisymm U.finrank_le (e.le.trans (H U hu hn).2))⟩
  intro U hu hn
  have du (i) (u : V) (h : u ∈ U) : D i u ∈ U :=
    U.sub_mem (hu.2 i _ (U.sub_mem h (hu.1 _ _ h))) (U.smul_mem _ h)
  have transport (w : W) (c : X →* ℂˣ) (P : Submodule ℂ V) (hp : KatoFlag.Flag θ {c} P) (hl : P ≤ U) :
      ∃ Q ≤ U, KatoFlag.Flag θ {tr c w} Q ∧ finrank ℂ P = finrank ℂ Q := by
    have hw' : w ∈ Subgroup.closure (Set.range s) := by rw [hg]; trivial
    suffices aux : ∀ z ∈ Subgroup.closure (Set.range s), ∀ d R, KatoFlag.Flag θ {d} R → R ≤ U →
        ∃ Q ≤ U, KatoFlag.Flag θ {tr d z} Q ∧ finrank ℂ R = finrank ℂ Q from aux w hw' c P hp hl
    have step (i : S) (d) (R : Submodule ℂ V) (hr : KatoFlag.Flag θ {d} R) (hrU : R ≤ U) :
        ∃ Q ≤ U, KatoFlag.Flag θ {tr d (s i)} Q ∧ finrank ℂ R = finrank ℂ Q := by
      refine ⟨R.map (D i),?_,?_,(imageDim (di i) R).symm⟩
      · rintro _ ⟨u,h,rfl⟩; exact du i u (hrU h)
      · simpa using hr.push (Q := ⊥) (M := {tr d (s i)}) .nil (D i) (by
        rintro A _ b hb u _ hrel
        obtain rfl : b = d := hb
        refine ⟨_,Set.mem_singleton _,fun x => Submodule.mem_sup_right ⟨_,hrel (r (s i) x),?_⟩⟩
        rw [map_sub,map_smul,← Module.End.mul_apply,inter,hinv] <;> rfl)
    let B := fun z : W => ∀ d R, KatoFlag.Flag θ {d} R → R ≤ U →
        ∃ Q ≤ U, KatoFlag.Flag θ {tr d z} Q ∧ finrank ℂ R = finrank ℂ Q
    have bm (a b) (fa : B a) (fb : B b) : B (a*b) := by
      intro d R hr h
      obtain ⟨Q,hQ,hq',e⟩ := fa d R hr h
      rw [← trm,e]; exact fb _ Q hq' hQ
    intro z hz
    suffices B z ∧ B z⁻¹ from this.1
    induction hz using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      rw [inv_eq_of_mul_eq_one_right (hs i)]; exact ⟨step i,step i⟩
    | one =>
      have b1 : B 1 := by intro d R hr h; rw [tr1]; exact ⟨R,h,hr,rfl⟩
      rw [inv_one]; exact ⟨b1,b1⟩
    | mul a b _ _ ia ib => rw [mul_inv_rev]; exact ⟨bm _ _ ia.1 ib.1,bm _ _ ib.2 ia.2⟩
    | inv a _ ia => rw [inv_inv]; exact ia.symm
  obtain ⟨u,huU,hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨_,⟨w,rfl⟩,z,hz,hz0,hzw⟩ := topflag.find hu.1 ⟨u,Submodule.mem_top,huU,hu0⟩
  have allw : ∀ χ ∈ O, ∃ u ∈ U, u ≠ 0 ∧ weight χ u := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨Q,hQ,hf,he⟩ := transport (w⁻¹*y) (tr t w) _ (base _ z hzw _ (Set.mem_singleton _))
      (lineIn hz)
    rw [trm,mul_inv_cancel_left] at hf
    have hne : Q ≠ ⊥ := by
      intro e; rw [e,finrank_span_singleton hz0] at he; simp at he
    obtain ⟨a,ha',ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨c,hc',b,hb,hb0,hbw⟩ := hf.find hu.1 ⟨a,ha',hQ ha',ha0⟩
    obtain rfl : c = tr t y := hc'
    exact ⟨b,hb,hb0,hbw⟩
  refine ⟨allw,?_⟩
  obtain ⟨b,hb,hb0,hbt⟩ := allw t ho
  have fixT (i) (hi : i ∈ J) : tr t (s i) = t := by
    apply MonoidHom.ext
    intro x
    apply Units.ext
    have e := DFunLike.congr_fun (hB i x) v
    simp only [Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply,LinearMap.smul_apply,
      hw _,map_inv,hJ i hi,inv_one,Units.val_one,one_smul,sub_self,map_zero] at e
    have he := (smul_eq_zero.mp e.symm).resolve_left hqC
    rw [← sub_smul] at he
    exact (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hv0)).symm
  have many (F : Finset S) (hF : F ⊆ J) : ∃ P ≤ U, KatoFlag.Flag θ {t} P ∧
      2 ^ F.card ≤ finrank ℂ P ∧ ∀ i ∈ J, i ∉ F → ∀ y ∈ P, θ (α i) y = y := by
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨ℂ ∙ b,lineIn hb,base _ _ hbt _ (Set.mem_singleton _),
        by simp [finrank_span_singleton hb0],?_⟩
      intro i hi _ y hy
      obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hy
      simp [hbt _,hJ i hi]
    | @insert i F hi ih =>
      obtain ⟨hiJ,hFJ⟩ := Finset.insert_subset_iff.mp hF
      obtain ⟨P,hP,hf,he,hfix⟩ := ih hFJ
      have sep (y : V) (hy : y ∈ P) (hy' : T i y ∈ P) : y = 0 := by
        have e := DFunLike.congr_fun (hA i) y
        have ei : θ (α i)⁻¹ (T i y) = T i y := by
          have e' := congrArg (θ (α i)⁻¹) (hfix i hiJ hi _ hy')
          rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply] at e'
          exact e'.symm
        simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,LinearMap.add_apply,
          Module.End.one_apply,hfix i hiJ hi y hy,ei,sub_self] at e
        have ez := (smul_eq_zero.mp e.symm).resolve_left hqC
        rw [← two_smul ℂ] at ez
        exact (smul_eq_zero.mp ez).resolve_left (by norm_num)
      have hdis : P ⊓ P.map (T i) = ⊥ := by
        apply eq_bot_iff.mpr
        rintro _ ⟨hx,y,hy,rfl⟩
        rw [sep y hy hx,map_zero]; exact Submodule.zero_mem _
      have hdim : finrank ℂ (P.map (T i)) = finrank ℂ P := by
        have inj' : Function.Injective (T i) := by
          apply LinearMap.ker_eq_bot.mp
          apply eq_bot_iff.mpr
          intro y hy
          change T i y = 0 at hy
          have e := DFunLike.congr_fun (hT i) y
          simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
            hy,map_zero,smul_zero,zero_add] at e
          exact (smul_eq_zero.mp e.symm).resolve_left (by exact_mod_cast (show q ≠ 0 by omega))
        exact imageDim inj' P
      refine ⟨P ⊔ P.map (T i),sup_le hP ?_,grow i P _ hf ?_,?_,?_⟩
      · rintro _ ⟨y,hy,rfl⟩; exact hu.2 i y (hP hy)
      · rintro c (rfl : c = t); exact fixT i hiJ
      · have ed := Submodule.finrank_sup_add_finrank_inf_eq P (P.map (T i))
        rw [hdis,hdim] at ed
        simp only [finrank_bot,add_zero] at ed
        rw [Finset.card_insert_of_notMem hi,pow_succ,ed]; omega
      · intro j hj hjF y hy
        obtain ⟨hne,hj'⟩ := not_or.mp (mt Finset.mem_insert.mpr hjF)
        obtain ⟨a,ha',_,⟨c,hc',rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
        rw [map_add,hfix j hj hj' a ha',← Module.End.mul_apply,(hcomm j hj i hiJ hne).eq,
          Module.End.mul_apply,hfix j hj hj' c hc']
  obtain ⟨P,hP,hf,he,_⟩ := many J (by rfl)
  have fo : O.Finite := Set.finite_range _
  obtain ⟨Q,hQ,_,hsize⟩ := KatoFlag.bound (a := θ) (U := U) fo.toFinset (2 ^ J.card) (by
    intro c hc'
    obtain ⟨y,rfl⟩ := fo.mem_toFinset.mp hc'
    obtain ⟨R,hR,hr,er⟩ := transport y t P hf hP
    exact ⟨R,hR,hr,he.trans_eq er⟩)
  rw [Set.ncard_eq_toFinset_card O fo]
  exact hsize.trans (Submodule.finrank_mono hQ)
