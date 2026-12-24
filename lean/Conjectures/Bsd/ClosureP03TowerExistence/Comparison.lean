import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Boundaries

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/H/Deletion.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

lemma bijective_of_duplicated {α β γ δ : Sort*} {f : α → β} {g : β → γ} {h : γ → δ}
    (h₁ : Bijective (g ∘ f)) (h₂ : Bijective (h ∘ g)) : Bijective f :=
  let hg : Bijective g := ⟨h₂.1.of_comp,h₁.2.of_comp⟩
  (hg.of_comp_iff' f).mp h₁

lemma Bundle.Γpull_bijective_iso (V : Bundle X m) (e : Y ≅ X) : Bijective (V.Γpull e.hom) :=
  bijective_of_duplicated (g := (V.pull e.hom).Γpull e.inv)
    (h := ((V.pull e.hom).pull e.inv).Γpull e.hom)
    (show Bijective (V.Γpull (e.inv ≫ e.hom)) by rw [e.inv_hom_id]; exact bijective_id)
    (show Bijective ((V.pull e.hom).Γpull (e.hom ≫ e.inv)) by rw [e.hom_inv_id]; exact bijective_id)

lemma Space.Subspace.pull_ι_of_le {U V : X.Subspace} (h : U ≤ V) : V.pull U.ι = ⊤ :=
  eq_top_iff.mpr fun _ x _ => h x.1 x.2

def Space.Subspace.pullIsoOfLe {U V : X.Subspace} (h : U ≤ V) :
    (U.pull V.ι).space ≅ U.space where
  hom := U.pullHom V.ι
  inv := (U.pull V.ι).lift (U.incl V h) (fun x => x.2)
  hom_inv_id := rfl
  inv_hom_id := rfl

namespace Cech

variable (V : Bundle X m)

def ExactCover (V : Bundle X m) (T : ι → X.Subspace) : Prop :=
  ∀ n, n ≠ 0 → Subsingleton (HC V T n)

def ExactOn (V : Bundle X m) (T : ι → X.Subspace) (U : X.Subspace) : Prop :=
  ExactCover (V.pull U.ι) (pull T U.ι)

variable {T : ι → X.Subspace} {S : κ → X.Subspace} {g : κ → ι} {n : ℕ}

lemma hc_subsingleton_iff : Subsingleton (HC V T n) ↔ Subsingleton ((complex V T).H n) :=
  (equiv V T n).toEquiv.subsingleton_congr

lemma cfPull_val_bijective (T : ι → X.Subspace) (u : Y ⟶ X) (w : Word ι n)
    (h : Bijective ((V.pull (meet T w).ι).Γpull ((meet T w).pullHom u))) :
    Bijective ((cfPull V T u).val w) := h

lemma pull_bijective_iso (T : ι → X.Subspace) (e : Y ≅ X) (n) :
    Bijective (cPull V T e.hom n) := by
  rw [cPull_eq,trans_bijective]
  exact Cx.Map.h_bijective (fun _ => (cfPull V T e.hom).term_bijective bijective_id
    (fun w => cfPull_val_bijective V T e.hom w
      ((V.pull (meet T w).ι).Γpull_bijective_iso ((meet T w).pullIso e)))) n

lemma ExactCover.iso {V : Bundle X m} (h : ExactCover V T) (e : Y ≅ X) :
    ExactCover (V.pull e.hom) (pull T e.hom) := fun n hn =>
  have := h n hn
  (pull_bijective_iso V T e n).2.subsingleton

lemma ExactOn.inf {V : Bundle X m} {U W : X.Subspace} (h : ExactOn V T (U ⊓ W)) :
    ExactOn (V.pull U.ι) (pull T U.ι) (W.pull U.ι) :=
  ExactCover.iso h (U.infIso W).symm

lemma ref_bijective_sub (T : ι → X.Subspace) {g : κ → ι} (hg : Bijective g) (n) :
    Bijective (cRef V (.sub T g) n) := by
  rw [cRef_eq,trans_bijective]
  exact Cx.Map.h_bijective (fun _ => (cfRef V (.sub T g)).term_bijective hg
    (fun _ => bijective_id)) n

lemma exactCover_of_top (i : ι) (hi : T i = ⊤) : ExactCover V T := by
  rintro (_|n) hn
  · exact (hn rfl).elim
  rw [hc_subsingleton_iff,Cx.vanish_iff_succ]
  refine (cf V T).exact_of_full i (fun w => ?_) (n+1)
  exact (V.pull (meet T w).ι).Γpull_bijective_iso (Space.Subspace.isoOfEq (meet T (cons i w)) (meet T w)
    (by rw [meet_cons,hi,top_inf_eq]))

lemma exactOn_self (i : ι) : ExactOn V T (T i) :=
  exactCover_of_top _ i (Space.Subspace.pull_ι_of_le le_rfl)

lemma deletion_mv (T : ι → X.Subspace) (U : X.Subspace) (hg : Injective g)
    (hU : ∀ i, i ∉ Set.range g → T i ≤ U) :
    Cx.MV (cxRef V (.sub T g)) (cxPull V T U.ι) (cxPull V (T ∘ g) U.ι)
      (cxRef (V.pull U.ι) (.sub (pull T U.ι) g)) := by
  refine Coeff.mv (cfRef V (.sub T g)) (cfPull V T U.ι) (cfPull V (T ∘ g) U.ι)
    (cfRef (V.pull U.ι) (.sub (pull T U.ι) g)) hg
    (fun _ _ _ => rfl) (fun _ _ => bijective_id) (fun _ _ => bijective_id) ?_
  intro n v hv
  have : ∃ j, v j ∉ Set.range g := by
    by_contra! h
    choose w hw using h
    exact hv ⟨w,funext hw⟩
  obtain ⟨j,hj⟩ := this
  exact cfPull_val_bijective V T U.ι v ((V.pull (meet T v).ι).Γpull_bijective_iso
    (Space.Subspace.pullIsoOfLe ((meet_le T v j).trans (hU _ hj))))

abbrev Off (i : ι) := {j // j ≠ i}

abbrev skip (i : ι) : Off i → ι := Subtype.val

lemma card_off_lt [Finite ι] (i : ι) : Nat.card (Off i) < Nat.card ι := by
  classical
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (show ¬ i ≠ i from not_not.mpr rfl)

lemma single_mv (T : ι → X.Subspace) (i : ι) :
    Cx.MV (cxRef V (.sub T (skip i))) (cxPull V T (T i).ι)
      (cxPull V (T ∘ skip i) (T i).ι)
      (cxRef (V.pull (T i).ι) (.sub (pull T (T i).ι) (skip i))) := by
  refine deletion_mv V T (T i) Subtype.val_injective (fun j hj => ?_)
  have : j = i := by_contra fun h => hj ⟨⟨j,h⟩,rfl⟩
  rw [this]

lemma subsingleton_of_empty [IsEmpty ι] (T : ι → X.Subspace) (n) : Subsingleton (HC V T n) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨_,hx⟩ := exists_rep x
  obtain ⟨_,hy⟩ := exists_rep y
  exact hx.ext hy (fun w => isEmptyElim (w 0))

lemma vanish_deletion (i : ι) (h : Subsingleton (HC V (T ∘ skip i) (n+1)))
    (k : Subsingleton (HC (V.pull (T i).ι) (pull (T ∘ skip i) (T i).ι) n)) :
    Subsingleton (HC V T (n+1)) := by
  have r := exactOn_self V (T := T) i (n+1) (Nat.succ_ne_zero n)
  rw [hc_subsingleton_iff] at h k r ⊢
  exact (single_mv V T i).vanish_succ n

lemma subsingleton_of_card_le [Finite ι] (T : ι → X.Subspace) (h : Nat.card ι ≤ n) :
    Subsingleton (HC V T n) := by
  induction hc : Nat.card ι using Nat.strong_induction_on generalizing X ι n with
  | ind c ih =>
    cases isEmpty_or_nonempty ι with
    | inl => exact subsingleton_of_empty ..
    | inr hι =>
      let i := hι.some
      have hi := (card_off_lt i).trans_eq hc
      cases n with
      | zero => omega
      | succ n =>
        exact vanish_deletion V i (ih _ hi _ _ (by omega) rfl) (ih _ hi _ _ (by omega) rfl)

lemma ref_bijective_iff (h : Refines S T g) (n) :
    Bijective (cRef V h n) ↔ Bijective ((cxRef V h).h n) := by
  rw [cRef_eq,trans_bijective]

lemma ref_bijective_of_exactCover (h : BasicCover T) (k : BasicCover S)
    (h' : ExactCover V T) (k' : ExactCover V S) (r : Refines S T g) (n) :
    Bijective (cRef V r n) := by
  by_cases hn : n = 0
  · subst n
    exact ref_bijective_zero V h k r
  have := h' n hn
  have := k' n hn
  exact ⟨fun _ _ _ => Subsingleton.elim ..,fun _ => ⟨0,Subsingleton.elim ..⟩⟩

lemma ref_bijective_single (h : BasicCover T) (i : ι) (k : BasicCover (T ∘ skip i))
    (e : ExactOn V (T ∘ skip i) (T i)) (n) :
    Bijective (cRef V (.sub T (skip i)) n) := by
  rw [ref_bijective_iff]
  apply (single_mv V T i).bijective_of_right
  intro j
  exact (ref_bijective_iff _ (.sub (pull T (T i).ι) (skip i)) j).mp
    (ref_bijective_of_exactCover _ (basic_pull h (T i).ι) (basic_pull k (T i).ι)
      (exactOn_self V i) e _ j)

lemma ref_bijective_trans {ρ : Type} (T : ι → X.Subspace) (g : κ → ι) (f : ρ → κ)
    (hg : Bijective (cRef V (.sub T g) n))
    (hf : Bijective (cRef V (.sub (T ∘ g) f) n)) :
    Bijective (cRef V (.sub T (g ∘ f)) n) := by
  have e : ⇑(cRef V (.sub T (g ∘ f)) n) =
      ⇑(cRef V (.sub (T ∘ g) f) n) ∘ ⇑(cRef V (.sub T g) n) :=
    funext (fun x => (ref_ref (.sub T g) (.sub _ f) x).symm)
  rw [e]
  exact hf.comp hg

lemma exactCover_of_ref (r : Refines S T g) (h : ∀ n, Bijective (cRef V r n))
    (k : ExactCover V S) : ExactCover V T := fun n hn =>
  have := k n hn
  (h n).1.subsingleton

theorem ref_bijective_deletion (h : BasicCover T) (hg : Injective g)
    (k : BasicCover (T ∘ g))
    (he : ∀ {n} (w : Word ι (n+1)), (∀ j, w j ∉ Set.range g) →
      ExactOn V (T ∘ g) (meet T w)) :
    ∀ n, Bijective (cRef V (.sub T g) n) := by
  induction hc : Nat.card ι using Nat.strong_induction_on generalizing X ι with
  | ind c ih =>
    by_cases sur : Surjective g
    · exact ref_bijective_sub V T ⟨hg,sur⟩
    obtain ⟨i,hi⟩ := not_forall.mp sur
    have := h.finite
    let f : κ → Off i := fun j => ⟨g j,fun e => hi ⟨j,e⟩⟩
    have hf : Injective f := fun _ _ eq => hg (congrArg Subtype.val eq)
    have hf' (j : Off i) (hj : j ∉ Set.range f) : skip i j ∉ Set.range g := by
      rintro ⟨x,hx⟩
      exact hj ⟨x,Subtype.ext hx⟩
    have k' : BasicCover (T ∘ skip i) := ⟨inferInstance,fun _ => h.basic _,
      (Refines.sub (T ∘ skip i) f).covers k.covers⟩
    have lt := (card_off_lt i).trans_eq hc
    intro n
    refine ref_bijective_trans V T (skip i) f (ref_bijective_single V h i k' ?_ n)
      (ih _ lt V k' hf k
        (fun w hw => he (skip i ∘ w) (fun j => hf' _ (hw j))) rfl n)
    have hi0 : ExactOn V (T ∘ g) (T i) := by
      simpa only [meet_one] using he (n := 0) (fun _ => i) (fun _ => hi)
    refine exactCover_of_ref (V.pull (T i).ι) (.sub (pull (T ∘ skip i) (T i).ι) f)
      (ih _ lt _ (basic_pull k' (T i).ι) hf (basic_pull k (T i).ι) ?_ rfl) hi0
    intro n' w hw
    have : ExactOn V (T ∘ g) (T i ⊓ meet T (skip i ∘ w)) := by
      rw [←meet_cons]
      apply he
      intro j
      cases j using Fin.cases with
      | zero => rw [cons,Fin.cons_zero]; exact hi
      | succ j => rw [cons,Fin.cons_succ]; exact hf' _ (hw j)
    exact this.inf

theorem ref_bijective_inl (h : BasicCover T) (k : BasicCover S)
    (e : ∀ {n} (w : Word κ (n+1)), ExactOn V T (meet S w)) :
    ∀ n, Bijective (cRef V (.inl T S) n) := by
  refine ref_bijective_deletion V (basic_sum h k) Sum.inl_injective h ?_
  intro n w hw
  have this (j) : ∃ i, Sum.inr i = w j := by
    cases eq : w j with
    | inl i => exact (hw j ⟨i,eq.symm⟩).elim
    | inr i => exact ⟨i,rfl⟩
  choose v hv using this
  rw [←show Sum.inr ∘ v = w from funext hv]
  exact e v

theorem ref_bijective_inr (h : BasicCover T) (k : BasicCover S)
    (e : ∀ {n} (w : Word ι (n+1)), ExactOn V S (meet T w)) :
    ∀ n, Bijective (cRef V (.inr T S) n) := by
  refine ref_bijective_deletion V (basic_sum h k) Sum.inr_injective k ?_
  intro n w hw
  have this (j) : ∃ i, Sum.inl i = w j := by
    cases eq : w j with
    | inr i => exact (hw j ⟨i,eq.symm⟩).elim
    | inl i => exact ⟨i,rfl⟩
  choose v hv using this
  rw [←show Sum.inl ∘ v = w from funext hv]
  exact e v

end Cech

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Clear.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

namespace Cech

variable {L : Line X} {s : X.Fn} {U : X.Subspace} {V : Bundle X m}

variable {T : ι → X.Subspace} {n : ℕ}

private theorem common_den {D : Type} [CommMonoid D] {J : Type} [Finite J]
    (P : J → D → Prop)
    (h : ∀ j, ∃ d, ∀ e, P j (d*e)) : ∃ d, ∀ j, P j d := by
  cases nonempty_fintype J
  choose d hd using h
  refine ⟨∏ j, d j,fun j => ?_⟩
  obtain ⟨e,he⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  exact he.symm ▸ hd j e

lemma cxMap_twist_val (hs : s ∈ L.sects) (c : (complex V T).obj n)
    (w : Word ι (n+1)) :
    (((cxMap T (V.mulTwist hs)).f n c) w).val =
      (meet T w).ι.comap s • (c w).val := by
  change (s • (1 : Matrix m m X.Fn)).map (meet T w).ι.comap * (c w).val = _
  rw [Mat.map_smul,Mat.map_one,Matrix.smul_mul,Matrix.one_mul]

section

variable {D : Type} [CommMonoid D] [Finite ι]

private lemma kill_cochain (r : Denoms X D) (hr : r.Defines U) (c : (complex V T).obj n)
    (hc : (cxPull V T U.ι).f n c = 0) :
    ∃ d, (cxMap T (V.mulTwist (r.mem d))).f n c = 0 := by
  obtain ⟨d,hd⟩ := common_den (fun w : Word ι (n+1) =>
    fun d => (meet T w).ι.comap (r.s d) • (c w).val = 0) (fun w => by
      let R := meet T w
      obtain ⟨d,dd⟩ := (r.pull R.ι).annihilate (c w).property (fun x hx => by
        have hy : U x.1 := (hr.pull R.ι x).mpr hx
        change read ((cxPull V T U.ι).f n c) w ⟨x.1,hy⟩ x.2 = _
        erw [hc,read_zero])
      change (meet T w).ι.comap (r.s d) • _ = 0 at dd
      exact ⟨d,fun e => by rw [mul_comm,map_mul,map_mul,mul_smul,dd,smul_zero]⟩)
  exact ⟨d,funext fun w => Subtype.ext ((cxMap_twist_val (r.mem d) c w).trans (hd w))⟩

private lemma clear_sect (r : Denoms X D) (hr : r.Defines U) (b : X.Bounded)
    (V : Bundle X m) {f : Matrix m Unit U.space.Fn} (hf : f ∈ (V.pull U.ι).sects) :
    ∃ d, ∃ g ∈ (V.twist (r.L d)).sects, g.map U.ι.comap = U.ι.comap (r.s d) • f := by
  refine r.clear b hr (Bundle.free _ Unit) V ?_
  rw [Bundle.pull_free]
  exact hf

private lemma extend_one (r : Denoms X D) (hr : r.Defines U) (V : Bundle X m)
    (R : X.Subspace) (b : R.space.Bounded)
    (z : ((V.pull U.ι).pull (R.pull U.ι).ι).sects) :
    ∃ d, ∀ e, ∃ g ∈ ((V.twist (r.L (d*e))).pull R.ι).sects,
      g.map (R.pullHom U.ι).comap =
        (R.pull U.ι).ι.comap (U.ι.comap (r.s (d*e))) • z.val := by
  let j := (R.swapIso U).hom
  let i := (U.swapIso R).hom
  have hz : z.val.map j.comap ∈ ((V.pull R.ι).pull (U.pull R.ι).ι).sects :=
    ((V.pull U.ι).pull (R.pull U.ι).ι).Γpull j z |>.property
  obtain ⟨d,g,hg,k⟩ := clear_sect (r.pull R.ι) (hr.pull R.ι) b
    (V.pull R.ι) hz
  have k' : g.map (R.pullHom U.ι).comap = (R.pull U.ι).ι.comap (U.ι.comap (r.s d)) • z.val :=
    (congrArg (fun m => Matrix.map m i.comap) k).trans (Mat.map_smul ..)
  refine ⟨d,fun e => ⟨R.ι.comap (r.s e) • g,?_,?_⟩⟩
  · rw [r.mul,←Bundle.twist_twist]
    rw [Bundle.pull_twist,Bundle.pull_twist]
    exact (Bundle.smul_mem ((r.pull R.ι).mem e) hg : _)
  · rw [Mat.map_smul,k',smul_smul,mul_comm d,map_mul,map_mul,map_mul]
    rfl

omit [Finite ι] in

private lemma cxMap_twist_comap_val (hs : s ∈ L.sects) (u : Y ⟶ X) {T : ι → Y.Subspace}
    (c : (complex (V.pull u) T).obj n) (w : Word ι (n+1)) :
    (((cxMap T (Bundle.comap_mem u (V.mulTwist hs))).f n c) w).val =
      (meet T w).ι.comap (u.comap s) • (c w).val := by
  change ((s • (1 : Matrix m m X.Fn)).map u.comap).map (meet T w).ι.comap * (c w).val = _
  rw [Mat.map_smul,Mat.map_one,Mat.map_smul,Mat.map_one,Matrix.smul_mul,Matrix.one_mul]

private lemma extend_cochain (r : Denoms X D) (hr : r.Defines U)
    (b : ∀ w : Word ι (n+1), (meet T w).space.Bounded)
    (z : (complex (V.pull U.ι) (pull T U.ι)).obj n) :
    ∃ d c, (cxPull (V.twist (r.L d)) T U.ι).f n c =
      (cxMap _ (Bundle.comap_mem U.ι (V.mulTwist (r.mem d)))).f n z := by
  obtain ⟨d,hd⟩ := common_den
    (fun w : Word ι (n+1) => fun d =>
      ∃ g ∈ ((V.twist (r.L d)).pull (meet T w).ι).sects,
        g.map ((meet T w).pullHom U.ι).comap =
          (meet (pull T U.ι) w).ι.comap (U.ι.comap (r.s d)) • (z w).val)
    (fun w => extend_one r hr V (meet T w) (b w) (z w))
  choose g hg k using hd
  exact ⟨d,fun w => ⟨g w,hg w⟩,funext fun w =>
    Subtype.ext ((k w).trans (cxMap_twist_comap_val (r.mem d) U.ι z w).symm)⟩

end

lemma clear_strict [Finite ι] (hs : s ∈ L.sects) {x : HC V T n}
    (z : (complex V T).Z n) (hz : cl V T n z = x)
    (h : (cxPull V T (L.D hs).ι).f n z.val = 0) :
    ∃ k : ℕ, Kills x (V.twist (k • L)) (s^k • 1) := by
  obtain ⟨d,hd⟩ := kill_cochain (.powers hs) (Denoms.powers_defines hs) z.val h
  exact ⟨d.toAdd,.of_rep (V.mulTwistPow hs d.toAdd) z hz hd⟩

lemma extend_cochain_pow [Finite ι] (hs : s ∈ L.sects)
    (b : ∀ w : Word ι (n+1), (meet T w).space.Bounded)
    (z : (complex (V.pull (L.D hs).ι) (pull T (L.D hs).ι)).obj n) :
    ∃ k : ℕ, ∃ c, (cxPull (V.twist (k • L)) T (L.D hs).ι).f n c =
      (cxMap _ (Bundle.comap_mem (L.D hs).ι (V.mulTwistPow hs k))).f n z :=
  extend_cochain (.powers hs) (Denoms.powers_defines hs) b z

lemma clear_pow [X.Admissible] (hT : BasicCover T) (hs : s ∈ L.sects)
    (x : HC V T n) (h : cPull V T (L.D hs).ι n x = 0) :
    ∃ k : ℕ, Kills x (V.twist (k • L)) (s^k • 1) := by
  have := hT.finite
  obtain ⟨z,rfl⟩ := cl_surj x
  rw [pull_cl] at h
  cases n with
  | zero => exact clear_strict hs z rfl ((cl_zero_iff _).mp h)
  | succ n =>
    obtain ⟨d,hd⟩ := (cl_succ_zero_iff _).mp h
    obtain ⟨k,c,hc⟩ := extend_cochain_pow hs (fun w =>
      have := (basic_meet hT.basic w).admissible
      Admissible.bounded _) d
    obtain ⟨z',hz',hz0⟩ := adjust _ z hd (V.mulTwistPow hs k) c hc
    obtain ⟨j,hj⟩ := clear_strict hs z' hz' hz0
    exact ⟨k+j,hj.pow_step hs⟩

lemma eq_zero_affine (hX : X.IsAffine) (hT : BasicCover T)
    {F : κ → X.Subspace} (hc : Covers F) (hb : ∀ j, (F j).Basic)
    (x : HC V T n) (h : ∀ j, cPull V T (F j).ι n x = 0) : x = 0 := by
  have := hX.admissible
  refine of_killIdeal (hX.ideal_eq_top _ ?_)
  intro R y
  obtain ⟨j,hj⟩ := hc y
  obtain ⟨M,f,hf,e⟩ := hb j
  have hz := h j
  rw [e] at hz hj
  obtain ⟨k,hk⟩ := clear_pow hT hf x hz
  obtain ⟨t,ht,ut⟩ := hX.exists_unit_sect (-(k • M)) y
  refine ⟨⟨f^k * t,Line.pair_reg (Line.pow_mem hf k) ht⟩, hk.dual ht, ?_⟩
  change IsUnit ((f ^ k : X.Fn) y * t y)
  rw [Fn.pow_apply]
  exact ((show IsUnit (f y) from hj).pow k).mul ut

theorem exactCover_of_affine (hX : X.IsAffine) (V : Bundle X m) (hT : BasicCover T) :
    ExactCover V T := by
  refine fun n hn => ⟨fun x y => sub_eq_zero.mp (eq_zero_affine hX hT hT.covers hT.basic _ ?_)⟩
  intro i
  have := exactOn_self V (T := T) i n hn
  exact Subsingleton.elim ..

end Cech

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Comparison.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

namespace Cech

variable (V : Bundle X m) {T : ι → X.Subspace} {S : κ → X.Subspace} {n : ℕ}

lemma chart_meet (h : Atlas T) (w : Word ι (n+1)) : (meet T w).IsChart := by
  rw [meet_succ]
  exact (h.chart _).inf (basic_meet h.basic _)

lemma affine_meet (h : Atlas T) (w : Word ι (n+1)) : (meet T w).space.IsAffine :=
  (chart_meet h w).affine

lemma exactOn_of_affine (h : BasicCover T) {U : X.Subspace} (hu : U.space.IsAffine) :
    ExactOn V T U :=
  exactCover_of_affine hu _ (basic_pull h _)

lemma ref_bijective_inl_atlas (h : BasicCover T) (k : Atlas S) :
    ∀ n, Bijective (cRef V (.inl T S) n) :=
  ref_bijective_inl V h k.toBasicCover
    (fun w => exactOn_of_affine V h (affine_meet k w))

lemma ref_bijective_inr_atlas (h : Atlas T) (k : BasicCover S) :
    ∀ n, Bijective (cRef V (.inr T S) n) :=
  ref_bijective_inr V h.toBasicCover k
    (fun w => exactOn_of_affine V k (affine_meet h w))

section

variable [X.Admissible]

lemma ref_bijective_aug (h : BasicCover T) :
    ∀ n, Bijective (cRef V (.inl T (fam X)) n) :=
  ref_bijective_inl_atlas V h (atlas_fam X)

variable {V}

lemma toH_aug (h : BasicCover T) (x : HC V (Sum.elim T (fam X)) n) :
    toH V T n (cRef V (.inl T (fam X)) n x) = cRef V (.inr T (fam X)) n x :=
  (comparison V T n).spec (ref_bijective_aug V h n) x

lemma toH_bijective_iff (h : BasicCover T) :
    Bijective (toH V T n) ↔ Bijective (cRef V (.inr T (fam X)) n) := by
  rw [← (ref_bijective_aug V h n).of_comp_iff (toH V T n)]
  exact iff_of_eq (congrArg Bijective (funext (toH_aug h)))

lemma toH_fam (x : V.H n) : toH V (fam X) n x = x := by
  let T := fam X
  let r := (Refines.refl T).elim (.refl T)
  have e := toH_aug (basic_fam X) (cRef V r n x)
  rw [ref_ref,ref_ref] at e
  exact (congrArg (toH V T n) (ref_id x).symm).trans (e.trans (ref_id x))

lemma toH_ref (h : BasicCover T) (k : BasicCover S)
    {g : κ → ι} (r : Refines S T g) (x : HC V T n) :
    toH V S n (cRef V r n x) = toH V T n x := by
  let r' := ((Refines.inl T (fam X)).comp r).elim (.inr T (fam X))
  obtain ⟨x,rfl⟩ := (ref_bijective_aug V h n).2 x
  rw [toH_aug h,ref_ref]
  have e := toH_aug k (cRef V r' n x)
  rw [ref_ref,ref_ref] at e
  exact e

lemma toH_map (h : BasicCover T) {W : Bundle X p} {a : Matrix p m X.Fn}
    (ha : a ∈ V.hom W) (x : HC V T n) :
    toH W T n (cMap T ha n x) = Bundle.Hmap ha n (toH V T n x) := by
  obtain ⟨x,rfl⟩ := (ref_bijective_aug V h n).2 x
  rw [map_ref,toH_aug h,toH_aug h,←map_ref]
  rfl

lemma toH_pull [Y.Admissible] (h : BasicCover T) (u : Y ⟶ X) (x : HC V T n) :
    toH _ _ _ (cPull V T u n x) = V.Hpull u n (toH V T n x) := by
  obtain ⟨x,rfl⟩ := (ref_bijective_aug V h n).2 x
  have hh := basic_pull (basic_sum h (basic_fam X)) u
  rw [toH_aug h]
  refine Eq.trans ?_ ((V.pullModel u n).eqn _).symm
  rw [pull_ref,pull_ref,toH_ref hh (basic_pull h u),toH_ref hh (basic_pull (basic_fam X) u)]

lemma toH_base (h : BasicCover T) (φ : A →+* B) (x : HC V T n) :
    toH _ _ _ (cBase V T φ n x) = V.Hbase φ n (toH V T n x) := by
  obtain ⟨x,rfl⟩ := (ref_bijective_aug V h n).2 x
  have hh := basic_base (basic_sum h (basic_fam X)) φ
  rw [toH_aug h]
  refine Eq.trans ?_ ((V.baseModel φ n).eqn _).symm
  rw [base_ref,base_ref,toH_ref hh (basic_base h φ),toH_ref hh (basic_base (basic_fam X) φ)]

end

theorem toH_bijective (h : Atlas T) (n : ℕ) : Bijective (toH V T n) := by
  have := h.admissible
  exact (toH_bijective_iff h.toBasicCover).mpr
    (ref_bijective_inr_atlas V h (basic_fam X) n)

def toHEquiv (h : Atlas T) (n : ℕ) : HC V T n ≃ₗ[A] V.H n :=
  LinearEquiv.ofBijective _ (toH_bijective V h n)

lemma toHEquiv_apply (h : Atlas T) (x : HC V T n) :
    toHEquiv V h n x = toH V T n x := rfl

variable {V}

lemma exactCover_iff (h : Atlas T) : ExactCover V T ↔ V.Acyclic :=
  forall_congr' fun n => forall_congr' fun _ => (toHEquiv V h n).toEquiv.subsingleton_congr

lemma exactOn_iff (h : Atlas T) {U : X.Subspace} (hu : U.Basic) :
    ExactOn V T U ↔ (V.pull U.ι).Acyclic :=
  exactCover_iff (atlas_pull h hu.chartAffine)

theorem toH_bijective_of_acyclic [X.Admissible] (h : BasicCover T)
    (k : ∀ {d} (w : Word ι (d+1)), (V.pull (meet T w).ι).Acyclic)
    (n : ℕ) : Bijective (toH V T n) :=
  (toH_bijective_iff h).mpr <|
    ref_bijective_inr V h (basic_fam X)
      (fun w => (exactOn_iff (atlas_fam X) (basic_meet h.basic w)).mpr (k w)) n

end Cech

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Pull.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

variable {n : ℕ}

namespace Bundle

variable (V : Bundle X m)

lemma H_subsingleton {T : ι → X.Subspace} (h : Atlas T) (hn : Nat.card ι ≤ n) :
    Subsingleton (V.H n) :=
  have := h.finite
  have := Cech.subsingleton_of_card_le V T hn
  (Cech.toH_bijective V h n).2.subsingleton

lemma acyclic_of_affine (h : X.IsAffine) : V.Acyclic :=
  have := h.admissible
  Cech.exactCover_of_affine h V (Cech.basic_fam X)

lemma H_bounded [X.Admissible] : ∃ N, ∀ n, N ≤ n → Subsingleton (V.H n) :=
  ⟨_,fun _ => V.H_subsingleton (Cech.atlas_fam X)⟩

section

variable [X.Admissible] [Y.Admissible] [Z.Admissible]

open Cech

lemma Hpull_id (x : V.H n) : V.Hpull (𝟙 X) n x = x := by
  rw [← toH_fam x, ← toH_pull (basic_fam X), pull_id]
  rfl

lemma Hpull_Hpull (u : Y ⟶ X) (v : Z ⟶ Y) (x : V.H n) :
    (V.pull u).Hpull v n (V.Hpull u n x) = V.Hpull (v ≫ u) n x := by
  have h := basic_fam X
  rw [← toH_fam x, ← toH_pull h, ← toH_pull (basic_pull h u), ← toH_pull h]
  exact congrArg (toH _ _ _) (pull_pull u v x)

lemma Hbase_id (x : V.H n) : V.Hbase (.id A) n x = x := by
  rw [← toH_fam x, ← toH_base (basic_fam X), Cech.base_id]
  rfl

set_option maxHeartbeats 650000 in
lemma Hbase_Hbase (φ : A →+* B) (ψ : B →+* C) (x : V.H n) :
    (V.base φ).Hbase ψ n (V.Hbase φ n x) = V.Hbase (ψ.comp φ) n x := by
  have h := basic_fam X
  rw [← toH_fam x, ← toH_base h, ← toH_base (basic_base h φ), ← toH_base h]
  exact congrArg (toH _ _ _) (base_base φ ψ x)

lemma Hbase_Hpull (φ : A →+* B) (u : Y ⟶ X) (x : V.H n) :
    (V.pull u).Hbase φ n (V.Hpull u n x) = (V.base φ).Hpull (u.base φ) n (V.Hbase φ n x) := by
  have h := basic_fam X
  rw [← toH_fam x, ← toH_pull h, ← toH_base h,
    ← toH_base (basic_pull h u), ← toH_pull (basic_base h φ)]
  exact congrArg (toH _ _ _) (base_pull φ u x)

variable {V} {W : Bundle X p} {a : Matrix p m X.Fn}

lemma Hpull_Hmap (u : Y ⟶ X) (ha : a ∈ V.hom W) (x : V.H n) :
    W.Hpull u n (Hmap ha n x) = Hmap (comap_mem u ha) n (V.Hpull u n x) := by
  have h := basic_fam X
  rw [← toH_fam x, ← toH_map h, ← toH_pull h, ← toH_pull h,
    ← toH_map (basic_pull h u), pull_map]

lemma Hbase_Hmap (φ : A →+* B) (ha : a ∈ V.hom W) (x : V.H n) :
    W.Hbase φ n (Hmap ha n x) = Hmap (extend_mem φ ha) n (V.Hbase φ n x) := by
  have h := basic_fam X
  rw [← toH_fam x, ← toH_map h, ← toH_base h, ← toH_base h,
    ← toH_map (basic_base h φ), base_map]

omit [X.Admissible] [Y.Admissible] in

lemma Hpull_congr {u v : Y ⟶ X} (e : u = v) (x : V.H n) :
    Hcongr (congrArg V.pull e) n (V.Hpull u n x) = V.Hpull v n x := by subst v; rfl

end

lemma Hpull_bijective [X.Admissible] (e : Y ≅ X) (n : ℕ) :
    Bijective (V.Hpull e.hom n) := by
  have e1 := Cech.pull_bijective_iso V (Cech.fam X) e n
  have e2 := Cech.toH_bijective (V.pull e.hom)
    (Cech.atlas_pull (Cech.atlas_fam X) (.iso e)) n
  exact (congrArg Bijective (funext (V.pullModel e.hom n).eqn)).mpr (e2.comp e1)

def HpullEquiv [X.Admissible] (e : Y ≅ X) (n : ℕ) :
    V.H n ≃ₗ[A] (V.pull e.hom).H n :=
  LinearEquiv.ofBijective _ (V.Hpull_bijective e n)

lemma HpullEquiv_apply [X.Admissible] (e : Y ≅ X) (x : V.H n) :
    V.HpullEquiv e n x = V.Hpull e.hom n x := rfl

lemma kill_pow [X.Admissible] {L : Line X} {s : X.Fn} (hs : s ∈ L.sects)
    (x : V.H n) (h : V.Hpull (L.D hs).ι n x = 0) :
    ∃ k : ℕ, Hmap (Bundle.smul_mem (Line.pow_mem hs k) V.one_mem) n x = 0 := by
  have bij := Cech.toH_bijective (V.pull (L.D hs).ι)
    (Cech.atlas_pull (Cech.atlas_fam X) (.D hs)) n
  have hz : Cech.cPull V (Cech.fam X) (L.D hs).ι n x = 0 :=
    bij.1 (by rw [map_zero,Cech.toH_pull (Cech.basic_fam X),Cech.toH_fam,h])
  obtain ⟨k,hk⟩ := Cech.clear_pow (Cech.basic_fam X) hs x hz
  exact ⟨k,hk.eq_zero _⟩

end Bundle

namespace Line

variable (L : Line X)

lemma H_subsingleton {T : ι → X.Subspace} (h : Atlas T) (hn : Nat.card ι ≤ n) :
    Subsingleton (L.H n) := L.bundle.H_subsingleton h hn

lemma acyclic_of_affine (h : X.IsAffine) : L.Acyclic := L.bundle.acyclic_of_affine h

lemma H_bounded [X.Admissible] : ∃ N, ∀ n, N ≤ n → Subsingleton (L.H n) := L.bundle.H_bounded

variable {M : Line X} {s : X.Fn}

section

variable [X.Admissible] [Y.Admissible] [Z.Admissible]

lemma Hpull_id (x : L.H n) : L.Hpull (𝟙 X) n x = x :=
  L.bundle.Hpull_id x

lemma Hpull_Hpull (u : Y ⟶ X) (v : Z ⟶ Y) (x : L.H n) :
    (L.pull u).Hpull v n (L.Hpull u n x) = L.Hpull (v ≫ u) n x :=
  L.bundle.Hpull_Hpull u v x

lemma Hbase_id (x : L.H n) : L.Hbase (.id A) n x = x :=
  L.bundle.Hbase_id x

set_option maxHeartbeats 650000 in
lemma Hbase_Hbase (φ : A →+* B) (ψ : B →+* C) (x : L.H n) :
    (L.base φ).Hbase ψ n (L.Hbase φ n x) = L.Hbase (ψ.comp φ) n x :=
  L.bundle.Hbase_Hbase φ ψ x

lemma Hbase_Hpull (φ : A →+* B) (u : Y ⟶ X) (x : L.H n) :
    (L.pull u).Hbase φ n (L.Hpull u n x) = (L.base φ).Hpull (u.base φ) n (L.Hbase φ n x) :=
  L.bundle.Hbase_Hpull φ u x

end

lemma Hpull_congr {u v : Y ⟶ X} (e : u = v) (x : L.H n) :
    Hcongr (congrArg L.pull e) n (L.Hpull u n x) = L.Hpull v n x := by subst v; rfl

lemma Hpull_bijective [X.Admissible] (e : Y ≅ X) (n : ℕ) :
    Bijective (L.Hpull e.hom n) := L.bundle.Hpull_bijective e n

def HpullEquiv [X.Admissible] (e : Y ≅ X) (n : ℕ) : L.H n ≃ₗ[A] (L.pull e.hom).H n :=
  L.bundle.HpullEquiv e n

lemma HpullEquiv_apply [X.Admissible] (e : Y ≅ X) (x : L.H n) :
    L.HpullEquiv e n x = L.Hpull e.hom n x := rfl

variable {L}

lemma comap_mem_sub (u : Y ⟶ X) (hs : s ∈ (M-L).sects) :
    u.comap s ∈ (M.pull u - L.pull u).sects :=
  (M-L).comap_mem u hs

lemma extend_mem_sub (φ : A →+* B) (hs : s ∈ (M-L).sects) :
    X.extend φ s ∈ (M.base φ - L.base φ).sects :=
  (M-L).extend_mem φ hs

lemma Hpull_Hmap [X.Admissible] [Y.Admissible] (u : Y ⟶ X)
    (hs : s ∈ (M-L).sects) (x : L.H n) :
    M.Hpull u n (Hmap hs n x) = Hmap (comap_mem_sub u hs) n (L.Hpull u n x) :=
  Bundle.Hpull_Hmap u (bundle_hom hs) x

lemma Hbase_Hmap [X.Admissible] (φ : A →+* B) (hs : s ∈ (M-L).sects) (x : L.H n) :
    M.Hbase φ n (Hmap hs n x) = Hmap (extend_mem_sub φ hs) n (L.Hbase φ n x) :=
  Bundle.Hbase_Hmap φ (bundle_hom hs) x

variable (L)

lemma mem_add_sub (hs : s ∈ M.sects) : s ∈ (M + L - L).sects := by
  rwa [add_sub_cancel_right]

lemma kill_pow [X.Admissible] (hs : s ∈ M.sects) (x : L.H n)
    (h : L.Hpull (M.D hs).ι n x = 0) :
    ∃ k : ℕ, Hmap (L.mem_add_sub (Line.pow_mem hs k)) n x = 0 := by
  obtain ⟨k,hk⟩ := L.bundle.kill_pow hs x h
  let hf : s^k • 1 ∈ L.bundle.hom (k • M + L).bundle := by
    rw [← twist_bundle]
    exact Bundle.smul_mem (Line.pow_mem hs k) L.bundle.one_mem
  refine ⟨k,?_⟩
  rw [Hmap, Bundle.Hmap_congr _ hf]
  · exact hk
  · exact Matrix.ext fun _ _ => (mul_one _).symm

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/BoundaryLES.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

namespace Cech

variable (V : Bundle X m) (T : κ → X.Subspace)

def compare (n : ℕ) : (complex V T).H n →ₗ[A] V.H n :=
  (toH V T n).comp (equiv V T n).symm.toLinearMap

def cls (n : ℕ) : (complex V T).Z n →ₗ[A] V.H n :=
  (toH V T n).comp (cl V T n)

variable {T}

lemma compare_bijective (h : Atlas T) (n : ℕ) : Bijective (compare V T n) :=
  (toH_bijective V h n).comp (equiv V T n).symm.bijective

variable {V} {n : ℕ}

lemma compare_cl (z : (complex V T).Z n) :
    compare V T n ((complex V T).cl n z) = cls V T n z := rfl

variable [X.Admissible]

lemma cls_ref (h : BasicCover T) {S : ι → X.Subspace} (k : BasicCover S)
    {g : ι → κ} (r : Refines S T g) (z : (complex V T).Z n) :
    cls V S n ((cxRef V r).z n z) = cls V T n z := by
  rw [cls,LinearMap.comp_apply,←ref_cl,toH_ref h k]; rfl

lemma cls_map (h : BasicCover T) {P : Bundle X p} {a : Matrix p m X.Fn}
    (ha : a ∈ V.hom P) (z : (complex V T).Z n) :
    cls P T n ((cxMap T ha).z n z) = Bundle.Hmap ha n (cls V T n z) := by
  rw [cls,LinearMap.comp_apply,←map_cl,toH_map h]; rfl

lemma cls_pull [Y.Admissible] (h : BasicCover T) (u : Y ⟶ X) (z : (complex V T).Z n) :
    cls _ _ n ((cxPull V T u).z n z) = V.Hpull u n (cls V T n z) := by
  rw [cls,LinearMap.comp_apply,←pull_cl,toH_pull h]; rfl

lemma cls_base (h : BasicCover T) (φ : A →+* B) (z : (complex V T).Z n) :
    cls _ _ n ((cxBase V T φ).z n z) = V.Hbase φ n (cls V T n z) := by
  rw [cls,LinearMap.comp_apply,←base_cl,toH_base h]; rfl

end Cech

namespace Bundle

open Cech

variable {V : Bundle X m} {P : Bundle X p} {a : Matrix p m X.Fn}

variable {W : ι → Space A} {Q : ∀ i, Bundle (W i) q} {b : ∀ i, Matrix q p (W i).Fn}

variable {ha : a ∈ V.hom P} {u : ∀ i, W i ⟶ X}
  {hb : ∀ i, b i ∈ (P.pull (u i)).hom (Q i)}

variable {T : κ → X.Subspace} {n : ℕ}

namespace ChartSESFamily

lemma admissible (e : ChartSESFamily ha u hb) [X.Admissible] (i) :
    (W i).Admissible :=
  (e.affine i).admissible

lemma ses (e : ChartSESFamily ha u hb) (h : Atlas T) :
    Cx.SES (cxMap T ha) (Cx.piMap (fun i => cxPre (u i) (hb i) T)) where
  inj n := by
    intro x y hxy
    funext w
    apply e.injective (chart_meet h w)
    exact congrFun hxy w
  ex n z := by
    constructor
    · intro hz
      have k (w : Word κ (n+1)) : ΓpreFamilyOn u hb (meet T w) (z w) = 0 :=
        funext fun i => congrFun (congrFun hz i) w
      choose y hy using fun w => (e.exact (chart_meet h w) _).mp (k w)
      exact ⟨y,funext hy⟩
    · rintro ⟨y,rfl⟩
      funext i w
      exact congrFun ((e.exact (chart_meet h w) (ΓmapOn ha _ (y w))).mpr ⟨_,rfl⟩) i
  surj n z := by
    choose y hy using fun w => e.surjective (chart_meet h w) (fun i => z i w)
    exact ⟨y,funext fun i => funext fun w => congrFun (hy w) i⟩

lemma exists_les (e : ChartSESFamily ha u hb) (h : Atlas T) :
    ∃ δ, LES (Hmap ha) (HpreFamily u hb) δ ∧
      ∀ n x y, BoundaryOn ha u hb T x y ↔ δ n x = y := by
  have := h.admissible
  have ad := e.admissible
  refine (e.ses h).pi_les (Hmap ha) (HpreFamily u hb)
    (compare V T) (compare P T) (fun i => compare (Q i) _)
    (compare_bijective _ h) (compare_bijective _ h)
    (fun i => compare_bijective _ (atlas_pull h (e.affine i))) ?_ ?_
    (fun n => cls _ _ n) (fun i n => cls _ _ n)
    (fun _ _ => compare_cl _) (fun _ _ _ => compare_cl _)
  · intro n x
    obtain ⟨z,rfl⟩ := (complex V T).cl_surj n x
    rw [Cx.Map.h_cl,compare_cl,compare_cl,cls_map h.toBasicCover]
  · intro i n y
    obtain ⟨z,rfl⟩ := (complex P T).cl_surj n y
    rw [Cx.Map.h_cl,compare_cl,compare_cl]
    change Hmap (hb i) n (P.Hpull (u i) n (cls _ _ _ z)) = _
    rw [←cls_pull h.toBasicCover,←cls_map (basic_pull h.toBasicCover _)]
    rfl

lemma unique_on (e : ChartSESFamily ha u hb) (h : Atlas T)
    {x : ∀ i, (Q i).H n} {y y'}
    (k : BoundaryOn ha u hb T x y) (k' : BoundaryOn ha u hb T x y') : y = y' := by
  obtain ⟨_,_,δ⟩ := e.exists_les h
  exact ((δ n x y).mp k).symm.trans ((δ n x y').mp k')

end ChartSESFamily

lemma read_pre {Y : Space A} {D : Bundle Y q} {b : Matrix q p Y.Fn}
    (u : Y ⟶ X) (hb : b ∈ (P.pull u).hom D)
    (d : (complex P T).obj n) (w : Word κ (n+1)) {R} (x : Y R)
    (hx : meet (Cech.pull T u) w x) :
    read ((cxPre u hb T).f n d) w x hx =
      b.map (Fn.eval x) * read d w (u x) hx :=
  read_map ((cxPull P T u).f n d) w x hx hb

variable {x : ∀ i, (Q i).H n} {y : V.H (n+1)}

variable [X.Admissible]

lemma BoundaryOn.ref [∀ i, (W i).Admissible]
    (k : BoundaryOn ha u hb T x y)
    {ρ : Type} {S : ρ → X.Subspace} {g : ρ → κ}
    (hT : BasicCover T) (hS : BasicCover S) (r : Refines S T g) :
    BoundaryOn ha u hb S x y := by
  obtain ⟨c,d,z,hd,hc,hx,hy⟩ := k
  refine ⟨(cxRef V r).z _ c, (cxRef P r).f _ d,
    fun i => (cxRef _ (r.pull (u i))).z _ (z i), ?_, ?_,
    fun i => (cls_ref (basic_pull hT _) (basic_pull hS _) _ _).trans (hx i),
    (cls_ref hT hS _ _).trans hy⟩
  · intro i
    rw [Cx.Map.z_val,←hd]
    exact cochain_ext fun _ _ _ _ => by simp only [read_pre,read_ref]; try rfl
  · rw [Cx.Map.z_val,Cx.Map.commute,←hc]
    exact cochain_ext fun _ _ _ _ => by simp only [read_map,read_ref]; try rfl

namespace ChartSESFamily

lemma unique (e : ChartSESFamily ha u hb) (h : Atlas T)
    {y'} (k : BoundaryOn ha u hb T x y) (k' : BoundaryFamily ha u hb x y') : y = y' := by
  have := e.admissible
  obtain ⟨ρ,S,hS,k'⟩ := k'
  have a := h.inf hS
  exact e.unique_on a
    (k.ref h.toBasicCover a.toBasicCover (g := Prod.fst) (fun _ => inf_le_left))
    (k'.ref hS a.toBasicCover (g := Prod.snd) (fun _ => inf_le_right))

private lemma spec (e : ChartSESFamily ha u hb) (h : Atlas T) :
    LES (Hmap ha) (HpreFamily u hb) (boundaryFamily ha u hb) ∧
      (∀ n, RepresentsBoundary ha u hb n (boundaryFamily ha u hb n)) ∧
      (∀ n x y, BoundaryOn ha u hb T x y ↔ boundaryFamily ha u hb n x = y) := by
  obtain ⟨δ,les,hδ⟩ := e.exists_les h
  have hrep (n) : RepresentsBoundary ha u hb n (δ n) := by
    intro x y
    exact ⟨fun k => e.unique h ((hδ n x _).mpr rfl) k,
      fun eq => ⟨_,T,h.toBasicCover,(hδ n x y).mpr eq⟩⟩
  have eq : boundaryFamily ha u hb = δ := by
    funext n
    exact LinearMap.ext fun x =>
      ((boundaryModel ha u hb n).rep ⟨_,hrep n⟩ x _).mp ((hrep n x _).mpr rfl)
  exact eq.symm ▸ And.intro les ⟨hrep,hδ⟩

lemma les_core (e : ChartSESFamily ha u hb) :
    LES (Hmap ha) (HpreFamily u hb) (boundaryFamily ha u hb) :=
  (e.spec (atlas_fam X)).1

lemma family_iff (e : ChartSESFamily ha u hb) :
    BoundaryFamily ha u hb x y ↔ boundaryFamily ha u hb n x = y :=
  (e.spec (atlas_fam X)).2.1 n x y

lemma on_iff (e : ChartSESFamily ha u hb) (h : Atlas T) :
    BoundaryOn ha u hb T x y ↔ boundaryFamily ha u hb n x = y :=
  (e.spec h).2.2 n x y

end ChartSESFamily

end Bundle

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Witness.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

namespace Bundle

open Cech

variable {V : Bundle X m} {P : Bundle X p} {a : Matrix p m X.Fn}

variable {W : ι → Space A} {Q : ∀ i, Bundle (W i) q} {b : ∀ i, Matrix q p (W i).Fn}

variable {ha : a ∈ V.hom P} {u : ∀ i, W i ⟶ X}
  {hb : ∀ i, b i ∈ (P.pull (u i)).hom (Q i)}

variable {T : κ → X.Subspace} {n : ℕ}

variable {x : ∀ i, (Q i).H n} {y : V.H (n+1)}

section

lemma cxPre_base {D : Bundle Y q} {b : Matrix q p Y.Fn} (φ : A →+* B)
    (u : Y ⟶ X) (hb : b ∈ (P.pull u).hom D) (d : (complex P T).obj n) :
    (cxPre (P := P.base φ) (u.base φ) (extend_mem φ hb : _) (Cech.base T φ)).f n ((cxBase P T φ).f n d) =
      (cxBase _ _ φ).f n ((cxPre u hb T).f n d) := by
  apply cochain_ext
  intro w R x hx
  erw [read_pre,read_base]
  exact (read_pre u hb d w (R:=R.restrict φ) x hx).symm

lemma cxMap_base (φ : A →+* B) (ha : a ∈ V.hom P) (d : (complex V T).obj n) :
    (cxMap (Cech.base T φ) (extend_mem φ ha)).f n ((cxBase V T φ).f n d) =
      (cxBase _ _ φ).f n ((cxMap T ha).f n d) :=
  cochain_ext fun w R x hx => by
    simp only [read_map,read_base]
    exact (read_map d w (R := R.restrict φ) x hx ha).symm

lemma BoundaryFamily.base [X.Admissible] [∀ i, (W i).Admissible]
    (h : BoundaryFamily ha u hb x y) (φ : A →+* B) :
    BoundaryFamily (extend_mem φ ha) (fun i => (u i).base φ)
      (fun i => (extend_mem φ (hb i) : _))
      (fun i => (Q i).Hbase φ n (x i)) (V.Hbase φ (n+1) y) := by
  obtain ⟨_,T,hT,c,d,z,hd,hc,hx,hy⟩ := h
  refine ⟨_,_,basic_base hT φ,
    (cxBase V T φ).z _ c,(cxBase P T φ).f _ d,
    fun i => (cxBase (Q i) (Cech.pull T (u i)) φ).z _ (z i), ?_,?_,?_,?_⟩
  · intro i
    exact (cxPre_base φ _ (hb i) d).trans (congrArg _ (hd i))
  · rw [Cx.Map.z_val,cxMap_base φ ha,Cx.Map.commute,hc]
  · intro i
    exact (cls_base (basic_pull hT (u i)) φ (z i)).trans (congrArg _ (hx i))
  · exact (cls_base hT φ c).trans (congrArg _ hy)

end

variable {m' p' q' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p']
  [Fintype q'] [DecidableEq q']

variable {V' : Bundle Y m'} {P' : Bundle Y p'}

variable {c : Matrix m' m Y.Fn} {d : Matrix p' p Y.Fn}

lemma cls_pre [X.Admissible] [Y.Admissible] (hT : BasicCover T)
    (v : Y ⟶ X) (hc : c ∈ (V.pull v).hom V') (z : (complex V T).Z n) :
    cls _ _ _ ((cxPre v hc T).z n z) = Hmap hc n (V.Hpull v n (cls _ _ _ z)) :=
  (cls_map (basic_pull hT v) hc ((cxPull _ _ _).z n z)).trans
    (congrArg _ (cls_pull hT v z))

private lemma read_eq (f : (complex P T).obj n) (w : Word κ (n+1)) {R} {s t : X R}
    (hs : meet T w s) (ht : meet T w t) (eq : s = t) :
    read f w s hs = read f w t ht := by subst t; rfl

section

variable [∀ i, (W i).Admissible]

private lemma lift_right [Z.Admissible] {D : Bundle Z q'} {e : Matrix q' p' Z.Fn}
    (hT : BasicCover T) (hb : ∀ i, b i ∈ (P.pull (u i)).hom (Q i))
    (f : (complex P T).obj n)
    (z : ∀ i, (complex (Q i) (Cech.pull T (u i))).Z n)
    (hz : ∀ i, (cxPre (u i) (hb i) T).f n f = (z i).val)
    (hx : ∀ i, cls _ _ _ (z i) = x i)
    (v : Y ⟶ X) (hd : d ∈ (P.pull v).hom P')
    (w : Z ⟶ Y) (he : e ∈ (P'.pull w).hom D)
    (x' : D.H n)
    (h : (e * d.map w.comap = 0 ∧ x' = 0) ∨
      ∃ (i : ι) (r : Z ⟶ W i) (a : Matrix q' q Z.Fn) (ha : a ∈ ((Q i).pull r).hom D),
        r ≫ u i = w ≫ v ∧
        e * d.map w.comap = a * (b i).map r.comap ∧
        Hmap ha n ((Q i).Hpull r n (x i)) = x') :
    ∃ z' : (complex D (Cech.pull (Cech.pull T v) w)).Z n,
      (cxPre w he _).f n ((cxPre v hd T).f n f) = z'.val ∧ cls _ _ _ z' = x' := by
  rcases h with ⟨he0,rfl⟩ | ⟨i,r,a,ha,eq,k,rfl⟩
  · refine ⟨0,cochain_ext ?_,map_zero _⟩
    intro Wd R s hs
    erw [read_pre,read_pre,←Matrix.mul_assoc]
    have k := congrArg (fun m => m.map (Fn.eval s)) he0
    rw [Matrix.map_mul,Mat.map_zero] at k
    exact (congrArg (· * _) k).trans (Matrix.zero_mul _)
  · have ref : Refines (Cech.pull (Cech.pull T v) w) (Cech.pull (Cech.pull T (u i)) r) id := by
      change Refines (Cech.pull T (w ≫ v)) (Cech.pull T (r ≫ u i)) id
      rw [eq]; exact .refl _
    refine ⟨(cxRef _ ref).z n ((cxPre r ha _).z n (z i)),?_,?_⟩
    · rw [Cx.Map.z_val,Cx.Map.z_val,←hz]
      refine cochain_ext fun Wd _ s hs => ?_
      simp only [read_pre,read_ref]
      erw [read_pre v hd, read_pre (u i) (hb i)]
      rw [←Matrix.mul_assoc,
        ←Matrix.mul_assoc (a.map _)]
      apply congrArg₂ (· * ·)
      · have k' := congrArg (fun m => m.map (Fn.eval s)) k
        rw [Matrix.map_mul,Matrix.map_mul] at k'
        exact k'
      · exact read_eq f Wd _ _ (congrArg (fun g : Z ⟶ X => g s) eq.symm)
    · rw [cls_ref (basic_pull (basic_pull hT _) _) (basic_pull (basic_pull hT _) _),
        cls_pre (basic_pull hT _),hx]

end

variable {ρ : Type} {W' : ρ → Space A} {Q' : ∀ j, Bundle (W' j) q'}

variable {u' : ∀ j, W' j ⟶ Y} {b' : ∀ j, Matrix q' p' (W' j).Fn}

variable {a' : Matrix p' m' Y.Fn}

lemma BoundaryFamily.map [X.Admissible] [Y.Admissible]
    [∀ i, (W i).Admissible] [∀ j, (W' j).Admissible]
    (h : BoundaryFamily ha u hb x y)
    (ha' : a' ∈ V'.hom P') (hb' : ∀ j, b' j ∈ (P'.pull (u' j)).hom (Q' j))
    (v : Y ⟶ X) (hc : c ∈ (V.pull v).hom V') (hd : d ∈ (P.pull v).hom P')
    {x' : ∀ j, (Q' j).H n}
    (left : a' * c = d * a.map v.comap)
    (right : ∀ j, (b' j * d.map (u' j).comap = 0 ∧ x' j = 0) ∨
      ∃ (i : ι) (r : W' j ⟶ W i) (s : Matrix q' q (W' j).Fn)
          (hs : s ∈ ((Q i).pull r).hom (Q' j)),
        r ≫ u i = u' j ≫ v ∧
        b' j * d.map (u' j).comap = s * (b i).map r.comap ∧
        Hmap hs n ((Q i).Hpull r n (x i)) = x' j) :
    BoundaryFamily ha' u' hb' x' (Hmap hc _ (V.Hpull v _ y)) := by
  obtain ⟨κ,T,hT,r,f,z,hz,hr,hx,hy⟩ := h
  choose z' hz' hx' using fun j =>
    lift_right hT hb f z hz hx v hd (u' j) (hb' j) (x' j) (right j)
  refine ⟨κ,_,basic_pull hT v,
    (cxPre v hc T).z _ r,(cxPre v hd T).f _ f,z',hz',?_,hx',
    (cls_pre hT v hc r).trans (congrArg (fun t => Hmap hc _ (V.Hpull v _ t)) hy)⟩
  rw [Cx.Map.commute,←hr,Cx.Map.z_val]
  refine cochain_ext fun w _ t ht => ?_
  erw [read_map,read_pre,read_pre,read_map,←Matrix.mul_assoc,
    ←Matrix.mul_assoc (d.map _)]
  have k := congrArg (fun m => m.map (Fn.eval t)) left
  rw [Matrix.map_mul,Matrix.map_mul] at k
  exact congrArg (· * _) k

end Bundle

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Good.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

namespace Bundle

variable [X.Admissible] [Y.Admissible]

set_option maxHeartbeats 650000 in
def Hweb (V : Bundle X m) (n : ℕ) : Web A where
  fiber φ := (V.base φ).H n
  send φ := V.Hbase φ n
  send_id x := V.Hbase_id x

variable {V : Bundle X m} {W : Bundle X p} {a : Matrix p m X.Fn}

lemma GoodBaseChange.good (h : V.GoodBaseChange) (n : ℕ) : (V.Hweb n).Good :=
  ⟨h.finite n, h.projective n, fun φ => h.bc φ n⟩

lemma goodBaseChange_iff : V.GoodBaseChange ↔ ∀ n, (V.Hweb n).Good :=
  ⟨GoodBaseChange.good, fun h => ⟨fun n => (h n).finite, fun n => (h n).projective,
    fun φ n => (h n).bc φ⟩⟩

set_option maxHeartbeats 650000 in
def HwebMap (ha : a ∈ V.hom W) (n : ℕ) : Web.Hom (V.Hweb n) (W.Hweb n) where
  app φ := Hmap (extend_mem φ ha) n
  comm φ x := by
    have h := (Hbase_Hmap (n := n) φ ha (show V.H n from x)).symm
    exact h

set_option maxHeartbeats 650000 in
def HwebPull (V : Bundle X m) (u : Y ⟶ X) (n : ℕ) :
    Web.Hom (V.Hweb n) ((V.pull u).Hweb n) where
  app φ := (V.base φ).Hpull (u.base φ) n
  comm φ x := by
    have h := (Hbase_Hpull (n := n) V φ u (show V.H n from x)).symm
    exact h

lemma GoodBaseChange.base (h : V.GoodBaseChange) (φ : A →+* B) :
    (V.base φ).GoodBaseChange where
  finite n := have := h.finite n; (h.bc φ n).finite_target
  projective n := have := h.projective n; (h.bc φ n).projective_target
  bc ψ n := ((h.bc φ n).comp_iff_of_eq rfl (V.Hbase_Hbase φ ψ)).mp (h.bc _ n)

omit [X.Admissible] in

lemma Concentrated.base {q : ℕ} (h : V.Concentrated q) (g : V.GoodBaseChange)
    (φ : A →+* B) : (V.base φ).Concentrated q :=
  fun n hn => (g.bc φ n).subsingleton_target (h n hn)

omit [Y.Admissible] in

lemma GoodBaseChange.pull (h : V.GoodBaseChange) (e : Y ≅ X) :
    (V.pull e.hom).GoodBaseChange := by
  have := Admissible.of_iso e.symm
  exact goodBaseChange_iff.mpr fun n => (h.good n).transfer (V.HwebPull e.hom n)
    (fun φ => Hpull_bijective (V.base φ) (baseIso e φ) n)

omit [Y.Admissible] in

lemma Concentrated.pull {q : ℕ} (h : V.Concentrated q) (e : Y ≅ X) :
    (V.pull e.hom).Concentrated q :=
  fun n hn => have := h n hn; (V.Hpull_bijective e n).2.subsingleton

omit [Y.Admissible] in

lemma Vanishes.pull (h : V.Vanishes) (e : Y ≅ X) : (V.pull e.hom).Vanishes :=
  fun n => have := h n; (V.Hpull_bijective e n).2.subsingleton

lemma zeroAll_subsingleton {n : ℕ} (h : (V.Hweb n).ZeroAll) : Subsingleton (V.H n) :=
  h (.id A)

lemma goodBaseChange_of_acyclic
    (acyc : ∀ {B : Type} [CommRing B] (φ : A →+* B), (V.base φ).Acyclic)
    (fin : Module.Finite A V.sects) (proj : Module.Projective A V.sects)
    (bc : ∀ {B : Type} [CommRing B] (φ : A →+* B), IsBC (V.Γbase φ)) :
    V.GoodBaseChange := by
  have h : V.Acyclic := acyc (.id A)
  constructor
  · rintro (_ | n)
    · exact Module.Finite.equiv V.equivH0
    · have := h (n+1) (Nat.succ_ne_zero _)
      infer_instance
  · rintro (_ | n)
    · exact Module.Projective.of_equiv V.equivH0
    · have := h (n+1) (Nat.succ_ne_zero _)
      infer_instance
  · rintro _ _ φ (_ | n)
    · exact (V.isBC_Hbase_zero_iff φ).mpr (bc φ)
    · exact IsBC.trivial_bc (h _ (Nat.succ_ne_zero _)) (acyc φ _ (Nat.succ_ne_zero _))

omit [X.Admissible] in

lemma goodBaseChange_of_affine (V : Bundle X m) (h : X.IsAffine)
    [Module.Finite A X.Reg] [Module.Projective A X.Reg] : V.GoodBaseChange :=
  have := h.admissible
  goodBaseChange_of_acyclic (fun φ => acyclic_of_affine _ (h.base φ))
    (V.finite_sects_affine h) (V.projective_sects_affine h) (fun φ => V.isBC_Γbase h φ)

end Bundle

namespace Line

variable {L M : Line X}

lemma GoodBaseChange.of_pic [X.Admissible] (h : L.GoodBaseChange)
    (e : L.pic = M.pic) : M.GoodBaseChange := by
  obtain ⟨s,hs,u⟩ := pic_eq.mp e
  exact Bundle.goodBaseChange_iff.mpr fun n =>
    (h.good n).transfer (Bundle.HwebMap (bundle_hom hs) n)
      (fun φ => Hmap_bijective (extend_mem_sub φ hs) (u.map _) n)

lemma Opens.of_pic {U : X.Subspace} (h : L.Opens U) (e : L.pic = M.pic) : M.Opens U := by
  obtain ⟨s,hs,u⟩ := pic_eq.mp e
  simpa only [sub_add_cancel, (D_eq_top hs).mpr u, top_inf_eq] using (opens_D _ hs).add h

lemma AmpleCover.of_pic (h : L.AmpleCover) (e : L.pic = M.pic) : M.AmpleCover :=
  h.mono (fun _ ho => ho.of_pic e)

lemma GoodBaseChange.pull [X.Admissible] (h : L.GoodBaseChange) (e : Y ≅ X) :
    (L.pull e.hom).GoodBaseChange :=
  Bundle.GoodBaseChange.pull h e

lemma Concentrated.pull [X.Admissible] {q : ℕ} (h : L.Concentrated q) (e : Y ≅ X) :
    (L.pull e.hom).Concentrated q :=
  Bundle.Concentrated.pull h e

lemma Vanishes.pull [X.Admissible] (h : L.Vanishes) (e : Y ≅ X) :
    (L.pull e.hom).Vanishes :=
  Bundle.Vanishes.pull h e

lemma Acyclic.pull [X.Admissible] (h : L.Acyclic) (e : Y ≅ X) : (L.pull e.hom).Acyclic :=
  Concentrated.pull h e

lemma GoodBaseChange.base [X.Admissible] (h : L.GoodBaseChange) (φ : A →+* B) :
    (L.base φ).GoodBaseChange :=
  Bundle.GoodBaseChange.base h φ

lemma Concentrated.base {q : ℕ} (h : L.Concentrated q) (g : L.GoodBaseChange)
    (φ : A →+* B) : (L.base φ).Concentrated q :=
  Bundle.Concentrated.base h g φ

lemma Acyclic.base (h : L.Acyclic) (g : L.GoodBaseChange)
    (φ : A →+* B) : (L.base φ).Acyclic :=
  Concentrated.base h g φ

lemma Polar.of_pic (h : L.Polar) (e : L.pic = M.pic) : M.Polar := by
  have := h.ample.admissible
  obtain ⟨N,hN⟩ := h.positive
  refine ⟨h.ample.of_pic e,N,?_⟩
  intro n hn
  have en : (n • L).pic = (n • M).pic := by rw [map_nsmul,map_nsmul,e]
  exact ⟨Concentrated.of_pic (hN n hn).1 en,(hN n hn).2.of_pic en⟩

lemma Polar.pull (h : L.Polar) (e : Y ≅ X) : (L.pull e.hom).Polar := by
  have := h.ample.admissible
  obtain ⟨N,hN⟩ := h.positive
  refine ⟨h.ample.pull (.iso e),N,?_⟩
  intro n hn
  rw [← pull_nsmul]
  exact ⟨(hN n hn).1.pull e,(hN n hn).2.pull e⟩

lemma Polar.base (h : L.Polar) (φ : A →+* B) : (L.base φ).Polar := by
  have := h.ample.admissible
  obtain ⟨N,hN⟩ := h.positive
  refine ⟨h.ample.base φ,N,?_⟩
  intro n hn
  rw [← base_nsmul]
  exact ⟨(hN n hn).1.base (hN n hn).2 φ,(hN n hn).2.base φ⟩

lemma Polar.nsmul (h : L.Polar) {m : ℕ} (hm : 0 < m) : (m • L).Polar := by
  obtain ⟨N,hN⟩ := h.positive
  refine ⟨h.ample.nsmul hm,N,?_⟩
  intro n hn
  rw [← mul_smul]
  exact hN _ (hn.trans (Nat.le_mul_of_pos_right n hm))

lemma polar_zero_of_affine (a : X.IsAffine) [Module.Finite A X.Reg] [Module.Projective A X.Reg] :
    (0 : Line X).Polar :=
  ⟨.affine_zero a,0,fun _ _ => ⟨acyclic_of_affine _ a, Bundle.goodBaseChange_of_affine _ a⟩⟩

lemma polar_zero_pt (A : Type) [CommRing A] : (0 : Line (pt A)).Polar :=
  have := finite_pt_reg (A := A)
  have := projective_pt_reg (A := A)
  polar_zero_of_affine (.pt A)

end Line

namespace Space.Projective

lemma of_iso [h : X.Projective] (e : X ≅ Y) : Y.Projective := by
  obtain ⟨_,hp⟩ := h.exists_polar
  exact (hp.pull e.symm).projective

instance base [h : X.Projective] (φ : A →+* B) : (X.base φ).Projective := by
  obtain ⟨_,hp⟩ := h.exists_polar
  exact (hp.base φ).projective

instance point (A : Type) [CommRing A] : (pt A).Projective :=
  (Line.polar_zero_pt A).projective

end Space.Projective

end Conjectures.Bsd.SeedEcTower.AG

end

end

end
