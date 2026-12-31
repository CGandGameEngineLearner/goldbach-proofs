import Mathlib


namespace OrbitLift
open MvPolynomial
variable {k : Type} [Field k] {n m : ℕ}
abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev Ind (n m : ℕ) := Fin m × Fin n × Fin n
def co (B : Fin m → Mat k n) : Ind n m → k := fun t => B t.1 t.2.1 t.2.2
def act (g : (Mat k n)ˣ) (B : Fin m → Mat k n) := fun i =>
  g.val * B i * (↑(g⁻¹) : Mat k n)
theorem tr (g : (Mat k n)ˣ) (f : MvPolynomial (Ind n m) k) :
    ∃ q : MvPolynomial (Ind n m) k, ∀ B : Fin m → Mat k n,
      eval (co B) q = eval (co (act g B)) f := by
  let F : Ind n m → MvPolynomial (Ind n m) k := fun t =>
    ∑ z, (∑ u, C (g.val t.2.1 u) * X (t.1,u,z)) * C ((↑(g⁻¹) : Mat k n) z t.2.2)
  refine ⟨aeval F f,fun B => ?_⟩
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | mul_X p i ih => simp only [map_mul,ih,aeval_X]; simp [F,co,act,Matrix.mul_apply]

theorem one (A : Fin m → Mat k n) : act 1 A = A := by funext i; simp [act]
theorem mul (g h : (Mat k n)ˣ) (A : Fin m → Mat k n) : act g (act h A) = act (g*h) A := by
  funext i
  simp [act,mul_inv_rev,mul_assoc]
end OrbitLift

namespace OrbitLift
open MvPolynomial
variable {k : Type} [Field k] {n m : ℕ}
abbrev Pair (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)
def pair (g : (Mat k n)ˣ) : Pair n → k :=
  Sum.elim (fun t => g.val t.1 t.2) (fun t => (↑(g⁻¹) : Mat k n) t.1 t.2)
theorem graph (K : Subgroup (Mat k n)ˣ)
    (hk : ∀ g : (Mat k n)ˣ, (∀ p : MvPolynomial (Fin n × Fin n) k, (∀ u : K,
      eval (fun t => u.val.val t.1 t.2) p = 0) → eval (fun t => g.val t.1 t.2) p = 0) → g ∈ K)
    (x : Pair n → k) (cl : ∀ p, (∀ y ∈ Set.range (fun u : K => pair u.val), eval y p = 0) →
         eval x p = 0) : x ∈ Set.range (fun u : K => pair u.val) := by
  let L : Mat k n := Matrix.of fun i j => x (.inl (i,j))
  let R : Mat k n := Matrix.of fun i j => x (.inr (i,j))
  have a : L * R = 1 := by
    ext i j
    let p : MvPolynomial (Pair n) k := (∑ u : Fin n, X (.inl (i,u)) * X (.inr (u,j))) -
      C ((1 : Mat k n) i j)
    have h : eval x p = 0 := by
      apply cl
      rintro _ ⟨u,rfl⟩
      have e := congrArg (fun w : Mat k n => w i j) (Units.mul_inv u.val)
      simpa [p,pair,sub_eq_zero,Matrix.mul_apply] using e
    simpa [p,sub_eq_zero,L,R,Matrix.mul_apply] using h
  let g : (Mat k n)ˣ := ⟨L,R,a,mul_eq_one_comm.mp a⟩
  have hg : g ∈ K := by
    apply hk
    intro p hp
    have h := cl (rename Sum.inl p) (by
      rintro _ ⟨u,rfl⟩
      rw [eval_rename]
      exact hp u)
    rw [eval_rename] at h
    exact h
  refine ⟨⟨g,hg⟩,?_⟩
  funext t
  rcases t with ⟨i,j⟩|⟨i,j⟩ <;> rfl

noncomputable def coord (A : Fin m → Mat k n) (t : Ind n m) : MvPolynomial (Pair n) k :=
  ∑ i, (∑ z, X (.inl (t.2.1,z)) * C (A t.1 z i)) * X (.inr (i,t.2.2))
theorem coord_act (A : Fin m → Mat k n) (g : (Mat k n)ˣ) :
    (fun t => eval (pair g) (coord A t)) = co (act g A) := by
  funext t
  simp [pair,coord,co,act,Matrix.mul_apply]
end OrbitLift

open OrbitLift MvPolynomial in
theorem OCB.main (chev : ∀ (k I J : Type) [Field k] [IsAlgClosed k] [Fintype I] [Fintype J]
    (S : Set (I → k)) (F : J → MvPolynomial I k),
    (∀ x : I → k, (∀ p, (∀ y ∈ S, eval y p = 0) → eval x p = 0) → x ∈ S) → S.Nonempty →
    let T := (fun x => fun j => eval x (F j)) '' S
    ∃ f, (∃ y ∈ T, eval y f ≠ 0) ∧ ∀ z,
      (∀ p, (∀ y ∈ T, eval y p = 0) → eval z p = 0) → eval z f ≠ 0 → z ∈ T) :
(by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    ∀ A : Fin m → H,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * (A i).val.val * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    let cl := fun (K : Subgroup Mˣ) (B : Fin m → M) =>
      ∀ f, (∀ g : K, ev (conj g.val) f = 0) → ev B f = 0
    ∀ K : Subgroup Mˣ, K ≤ H →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
      ∃ f, ev (conj 1) f ≠ 0 ∧ ∀ B, cl K B → ev B f ≠ 0 → ∃ g : K, conj g.val = B) := by
  intro k _ _ _ n m M H val hc A conj ev cl K le hk
  let a := fun i => (A i).val.val
  let S := Set.range fun g : K => pair g.val
  let F := coord a
  let T := (fun x => fun j => eval x (F j)) '' S
  have aux (x) (hx : x ∈ T) : ∃ g : K, co (conj g.val) = x := by
    obtain ⟨_,⟨g,rfl⟩,rfl⟩ := hx
    exact ⟨g,(coord_act a g.val).symm⟩
  have sub (g : K) : co (conj g.val) ∈ T := by
    exact ⟨pair g.val,⟨g,rfl⟩,coord_act a g.val⟩
  obtain ⟨f,⟨y,hy,ny⟩,pr⟩ := chev k _ _ S F (graph K hk) (Set.range_nonempty _)
  obtain ⟨g,rfl⟩ := aux y hy
  obtain ⟨q,lq⟩ := OrbitLift.tr g.val f
  have rot (u : K) : act g.val (conj u.val) = conj (g*u).val := OrbitLift.mul g.val u.val a
  refine ⟨q,?_,?_⟩
  · change eval (co (conj (1 : K).val)) q ≠ 0
    rw [lq,rot,mul_one]
    exact ny
  intro B hb hq
  have mem : co (act g.val B) ∈ T := by
    apply pr
    · intro p hp
      obtain ⟨r,hr⟩ := OrbitLift.tr g.val p
      rw [← hr]
      apply hb
      intro u
      change eval (co (conj u.val)) r = 0
      rw [hr,rot]
      exact hp _ (sub _)
    rw [← lq]
    exact hq
  obtain ⟨u,hu⟩ := aux _ mem
  have eq : act g.val B = conj u.val := by
    funext i
    ext r s
    exact (congrFun hu (i,r,s)).symm
  refine ⟨g⁻¹ * u,?_⟩
  change act (g.val⁻¹ * u.val) a = B
  rw [← OrbitLift.mul]
  change act g.val⁻¹ (conj u.val) = B
  rw [← eq,OrbitLift.mul,inv_mul_cancel,OrbitLift.one]


namespace OrbitChev

open Topology MvPolynomial

theorem uniform {k J : Type} [Field k] (C : (J → k) → Prop)
    (U : Set (PrimeSpectrum (MvPolynomial J k))) (hu : IsConstructible U) :
    ∀ r : MvPolynomial J k, (∃ z, C z ∧ eval z r ≠ 0) →
      ∃ f : MvPolynomial J k, (∃ z, C z ∧ eval z f ≠ 0) ∧
        (∀ z, C z → eval z f ≠ 0 → eval z r ≠ 0) ∧
        ∀ x y, C x → C y → eval x f ≠ 0 → eval y f ≠ 0 →
          (pointToPoint x ∈ U ↔ pointToPoint y ∈ U) := by
  classical
  induction hu using IsConstructible.empty_union_induction with
  | open_retrocompact U ho _ =>
    intro r hr
    by_cases h : ∃ z, C z ∧ eval z r ≠ 0 ∧ pointToPoint z ∈ U
    · obtain ⟨z,hz,rz,zu⟩ := h
      obtain ⟨s,hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp ho.isClosed_compl
      have bad : pointToPoint z ∉ PrimeSpectrum.zeroLocus s := by
        rw [← hs]
        exact not_not.mpr zu
      rw [PrimeSpectrum.mem_zeroLocus] at bad
      obtain ⟨p,hp,pz⟩ := Set.not_subset.mp bad
      have aux (x : J → k) : p ∈ (pointToPoint (k:=k) x).asIdeal ↔ eval x p = 0 := by
        rw [← aeval_eq_eval]
        exact mem_vanishingIdeal_singleton_iff x p
      have good (x : J → k) (hx : eval x (r*p) ≠ 0) : pointToPoint x ∈ U := by
        by_contra hx'
        have h0 : pointToPoint x ∈ PrimeSpectrum.zeroLocus s :=
          hs ▸ (show pointToPoint (k:=k) x ∈ Uᶜ from hx')
        have h1 := (aux x).mp ((PrimeSpectrum.mem_zeroLocus _ _).mp h0 hp)
        exact hx (by rw [map_mul,h1,mul_zero])
      refine ⟨r*p,⟨z,hz,?_⟩,?_,fun x y _ _ hx hy => iff_of_true (good x hx) (good y hy)⟩
      · rw [map_mul]
        exact mul_ne_zero rz (mt (aux z).mpr pz)
      · intro x _ hx h0
        exact hx (by rw [map_mul,h0,zero_mul])
    · refine ⟨r,hr,fun _ _ hx => hx,?_⟩
      exact fun x y cx cy hx hy => iff_of_false (fun j => h ⟨x,cx,hx,j⟩) (fun j => h ⟨y,cy,hy,j⟩)
  | union s _ t _ ih jh =>
    intro r hr
    obtain ⟨p,hp,pr,hps⟩ := ih r hr
    obtain ⟨q,hq,qp,hqt⟩ := jh p hp
    exact ⟨q,hq,fun x hx rx => pr x hx (qp x hx rx),fun x y cx cy hx hy =>
      or_congr (hps x y cx cy (qp x cx hx) (qp y cy hy)) (hqt x y cx cy hx hy)⟩
  | compl s _ ih =>
    intro r hr
    obtain ⟨p,hp,pr,hps⟩ := ih r hr
    exact ⟨p,hp,pr,fun x y cx cy hx hy => not_congr (hps x y cx cy hx hy)⟩

theorem prin (k I J : Type) [Field k] [IsAlgClosed k] [Fintype I] [Fintype J]
    (S : Set (I → k)) (F : J → MvPolynomial I k)
    (closed : ∀ x : I → k, (∀ p, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
      MvPolynomial.eval x p = 0) → x ∈ S) (ne : S.Nonempty) :
    let T := (fun x => fun j => MvPolynomial.eval x (F j)) '' S
    ∃ f, (∃ y ∈ T, MvPolynomial.eval y f ≠ 0) ∧
      ∀ z, (∀ p, (∀ y ∈ T, MvPolynomial.eval y p = 0) → MvPolynomial.eval z p = 0) →
      MvPolynomial.eval z f ≠ 0 → z ∈ T := by
  classical
  intro T
  let R := MvPolynomial.vanishingIdeal k S
  let φ : MvPolynomial J k →+* MvPolynomial I k := (aeval F).toRingHom
  let U := PrimeSpectrum.comap φ '' PrimeSpectrum.zeroLocus (R : Set (MvPolynomial I k))
  have hφ : φ.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k (MvPolynomial J k))
    have eq : φ.comp (algebraMap k (MvPolynomial J k)) = algebraMap k (MvPolynomial I k) :=
      RingHom.ext (fun a => (aeval F).commutes a)
    rw [eq,RingHom.finiteType_algebraMap]
    infer_instance
  have cu : IsConstructible U := by
    apply PrimeSpectrum.isConstructible_comap_image hφ
    have fg : R.FG := IsNoetherian.noetherian R
    exact ((PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg fg).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl).of_compl
  have ev (x : I → k) (p : MvPolynomial J k) :
      eval x (φ p) = eval (fun j => eval x (F j)) p := by
    have eq : (aeval x).comp (aeval F) = (aeval (fun j => eval x (F j)) :
        MvPolynomial J k →ₐ[k] k) := by
      ext j
      rw [AlgHom.comp_apply,aeval_X,aeval_X,aeval_eq_eval]
    have hx := DFunLike.congr_fun eq p
    rw [AlgHom.comp_apply,aeval_eq_eval,aeval_eq_eval] at hx
    exact hx
  have mem {L : Type} (y : L → k) (p : MvPolynomial L k) :
      p ∈ (pointToPoint (k:=k) y).asIdeal ↔ eval y p = 0 := by
    rw [← aeval_eq_eval]
    exact mem_vanishingIdeal_singleton_iff y p
  have eq (z : J → k) : pointToPoint z ∈ U ↔ z ∈ T := by
    constructor
    · rintro ⟨P,hp,he⟩
      obtain ⟨M,hm,le⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
      obtain ⟨x,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal k hm
      have xs : x ∈ S := by
        apply closed
        intro p hz
        apply (mem x p).mp
        apply le
        apply (PrimeSpectrum.mem_zeroLocus _ _).mp hp
        exact (MvPolynomial.mem_vanishingIdeal_iff.mpr fun y hy =>
          by rw [aeval_eq_eval]; exact hz y hy)
      refine ⟨x,xs,?_⟩
      funext j
      let p := (X j : MvPolynomial J k) - C (z j)
      have pm : p ∈ (pointToPoint (k:=k) z).asIdeal := (mem z p).mpr (by simp [p])
      rw [← he] at pm
      have hz := (mem x (φ p)).mp (le pm)
      rw [ev] at hz
      simpa [p,sub_eq_zero] using hz
    · rintro ⟨x,hx,rfl⟩
      refine ⟨pointToPoint x,?_,?_⟩
      · rw [PrimeSpectrum.mem_zeroLocus]
        intro p hp
        exact (mem x p).mpr (by simpa only [aeval_eq_eval] using
          (MvPolynomial.mem_vanishingIdeal_iff.mp hp x hx))
      apply PrimeSpectrum.ext
      apply Ideal.ext
      intro p
      change φ p ∈ (pointToPoint (k:=k) x).asIdeal ↔ _
      rw [mem,mem,ev]
  let D := fun z : J → k => ∀ p : MvPolynomial J k, (∀ y ∈ T, eval y p = 0) → eval z p = 0
  have td : ∀ y ∈ T, D y := fun y hy _ h => h y hy
  obtain ⟨u,hu⟩ := ne
  have t0 : (fun j => eval u (F j)) ∈ T := ⟨u,hu,rfl⟩
  obtain ⟨f,⟨w,hw,nw⟩,_,same⟩ := uniform D U cu 1 ⟨_,td _ t0,by simp⟩
  have ex : ∃ y ∈ T, eval y f ≠ 0 := by
    by_contra! hh
    exact nw (hw f hh)
  obtain ⟨y,hy,ny⟩ := ex
  exact ⟨f,⟨y,hy,ny⟩,fun z hz nz => (eq z).mp
    ((same y z (td y hy) hz ny nz).mp ((eq y).mpr hy))⟩

end OrbitChev


theorem CompFwd.all : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    ∀ A : Fin m → H,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * (A i).val.val * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    let cl := fun (K : Subgroup Mˣ) (B : Fin m → M) =>
      ∀ f, (∀ g : K, ev (conj g.val) f = 0) → ev B f = 0
    let closedOrb := fun K : Subgroup Mˣ => ∀ B, cl K B → ∃ g : K, conj g.val = B
    ∀ K : Subgroup Mˣ, K ≤ H → (K.subgroupOf H).Normal →
      (K.subgroupOf H).FiniteIndex →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
      (∀ g : Mˣ, ∀ f, ∃ q, ∀ B : Fin m → M, ev B q = ev (fun i => g.val * B i * (↑(g⁻¹) : M)) f) →
      (closedOrb K → closedOrb H)) := by
  classical
  intro k _ _ _ n m M H val _ A conj ev cl closedOrb K le _ fi _ tr ck B hB
  let T := H ⧸ K.subgroupOf H
  letI : Fintype T := Fintype.ofFinite _
  let pull (g : Mˣ) (C : Fin m → M) := fun i => g.val * C i * (↑(g⁻¹) : M)
  have pc (u v : Mˣ) : pull u (conj v) = conj (u * v) := by
    funext i
    simp only [pull,conj,mul_inv_rev,Units.val_mul,mul_assoc]
  have pcan (u : Mˣ) : pull u (pull u⁻¹ B) = B := by
    funext i
    simp [pull,← mul_assoc]
  by_contra hn
  have hh (t : T) : ¬ cl K (pull t.out.val⁻¹ B) := by
    intro h
    obtain ⟨g,hg⟩ := ck _ h
    apply hn
    refine ⟨⟨t.out.val * g.val,H.mul_mem t.out.property (le g.property)⟩,?_⟩
    change conj (t.out.val * g.val) = B
    rw [← pc,hg,pcan]
  have cut (t : T) : ∃ f, (∀ g : K, ev (conj g.val) f = 0) ∧
      ev (pull t.out.val⁻¹ B) f ≠ 0 := by
    have z := hh t
    unfold cl at z
    exact not_forall.mp z |>.imp fun _ a => not_imp.mp a
  choose f hf hnz using cut
  choose q hq using fun t : T => tr t.out.val⁻¹ (f t)
  have eq (t : T) (C : Fin m → M) : ev C (q t) = ev (pull t.out.val⁻¹ C) (f t) := hq t C
  have pe (C : Fin m → M) : ev C (∏ t, q t) = ∏ t, ev C (q t) := by
    unfold ev
    exact map_prod _ _ _
  have hz : ev B (∏ t, q t) = 0 := by
    apply hB
    intro g
    rw [pe]
    let t : T := QuotientGroup.mk g
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    rw [eq,pc]
    have hk : t.out⁻¹ * g ∈ K.subgroupOf H :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' t)
    exact hf t ⟨t.out.val⁻¹ * g.val,hk⟩
  rw [pe] at hz
  exact Finset.prod_ne_zero_iff.mpr (fun t _ => by rw [eq]; exact hnz t) hz


theorem CompRev.all : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    ∀ A : Fin m → H,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * (A i).val.val * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    let cl := fun (K : Subgroup Mˣ) (B : Fin m → M) =>
      ∀ f, (∀ g : K, ev (conj g.val) f = 0) → ev B f = 0
    let closedOrb := fun K : Subgroup Mˣ => ∀ B, cl K B → ∃ g : K, conj g.val = B
    ∀ K : Subgroup Mˣ, K ≤ H → (K.subgroupOf H).Normal →
      (K.subgroupOf H).FiniteIndex →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
      (∀ g : Mˣ, ∀ f, ∃ q, ∀ B : Fin m → M,
        ev B q = ev (fun i => g.val * B i * (↑(g⁻¹) : M)) f) →
      (∃ f, ev (conj 1) f ≠ 0 ∧ ∀ B, cl K B → ev B f ≠ 0 → ∃ g : K, conj g.val = B) →
      (closedOrb H → closedOrb K)) := by
  intro k _ _ _ n m M H val _ A conj ev cl closedOrb K le norm fi _ tr pr ch B hb
  have pull (u : Mˣ) (f) : ∃ q, ∀ v : Mˣ, ev (conj v) q = ev (conj (u*v)) f := by
    obtain ⟨q,hq⟩ := tr u f
    refine ⟨q,fun v => ?_⟩
    rw [hq]
    simp only [conj, mul_inv_rev, Units.val_mul, mul_assoc]
  have bh : cl H B := fun p hp => hb p (fun z => hp ⟨z.val, le z.property⟩)
  obtain ⟨g,rfl⟩ := ch B bh
  have left (u v : Mˣ) (hu : u ∈ K) (hv : cl K (conj v)) :
      cl K (conj (u*v)) := by
    intro p hp
    obtain ⟨q,hq⟩ := pull u p
    rw [← hq]
    apply hv
    intro z
    rw [hq]
    exact hp ⟨u*z.val,K.mul_mem hu z.property⟩
  have way (u : Mˣ) (hu : u ∈ K) :
      ∃ t : Mˣ, t ∈ K ∧ g.val * u = t * g.val := by
    refine ⟨g.val * u * g.val⁻¹,?_,by simp [mul_assoc]⟩
    exact norm.conj_mem ⟨u,le hu⟩ hu g
  have powers (j : ℕ) : cl K (conj (g.val ^ j)) := by
    induction j with
    | zero =>
      rw [pow_zero]
      exact fun p hp => hp 1
    | succ j ih =>
      rw [pow_succ']
      intro p hp
      obtain ⟨q,hq⟩ := pull g.val p
      rw [← hq]
      apply ih
      intro u
      obtain ⟨t,ht,e⟩ := way u.val u.property
      rw [hq,e]
      exact left t _ ht hb p hp
  obtain ⟨j,hj,_,hjK⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fi.index_ne_zero g
  have ip : cl K (conj g.val⁻¹) := by
    have mem : g.val ^ j ∈ K := hjK
    have e : (g.val ^ j)⁻¹ * g.val ^ (j-1) = g.val⁻¹ := by
      cases j with
      | zero => omega
      | succ j => rw [pow_succ, mul_inv_rev]; simp [mul_assoc]
    rw [← e]
    exact left _ _ (K.inv_mem mem) (powers _)
  obtain ⟨f,hf,pr'⟩ := pr
  obtain ⟨q,hq⟩ := pull g.val f
  have hit : ∃ u : K, ev (conj u.val) q ≠ 0 := by
    by_contra! neg
    have e := ip q neg
    rw [hq,mul_inv_cancel] at e
    exact hf e
  obtain ⟨u,hu⟩ := hit
  obtain ⟨t,ht,e⟩ := way u.val u.property
  rw [hq,e] at hu
  obtain ⟨v,hv⟩ := pr' _ (left t _ ht hb) hu
  refine ⟨⟨t⁻¹*v.val,K.mul_mem (K.inv_mem ht) v.property⟩,?_⟩
  have eq (a b : Mˣ) : conj (a*b) = fun i => a.val * conj b i * (↑(a⁻¹) : M) := by
    simp only [conj, mul_inv_rev, Units.val_mul, mul_assoc]
  change conj (t⁻¹ * v.val) = conj g.val
  rw [eq,hv,← eq, inv_mul_cancel_left]

theorem Conjectures.LanglandsBridges.BridgeComponentOrbitClosed : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    ∀ A : Fin m → H,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * (A i).val.val * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    let cl := fun (K : Subgroup Mˣ) (B : Fin m → M) =>
      ∀ f, (∀ g : K, ev (conj g.val) f = 0) → ev B f = 0
    let closedOrb := fun K : Subgroup Mˣ => ∀ B, cl K B → ∃ g : K, conj g.val = B
    ∀ K : Subgroup Mˣ, K ≤ H → (K.subgroupOf H).Normal →
      (K.subgroupOf H).FiniteIndex →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
      (closedOrb K ↔ closedOrb H)) := by
  intro k _ _ _ n m M H val hc A conj ev cl closedOrb K le norm fi kc
  exact ⟨CompFwd.all k n m H hc A K le norm fi kc OrbitLift.tr,
    CompRev.all k n m H hc A K le norm fi kc OrbitLift.tr
      (OCB.main OrbitChev.prin k n m H hc A K le kc)⟩
