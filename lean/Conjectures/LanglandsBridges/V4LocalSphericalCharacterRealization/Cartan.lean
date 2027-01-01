import Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization.Geometry

namespace InnerFlag
noncomputable section
open SatakeData SatakeData.Reverse LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WN DoubleCoset
open SatakeData.Descent SatakeCount
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
  {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r} {q : ℕ}
  {D : Finset (Lattice r × Lattice r)} {h : Lattice r} {v : Fin n → ℤ}
  (P : PlaceData K E n) {t : P.Fˣ}

set_option maxHeartbeats 3000000 in
lemma tri_tw {b : (M E n)ˣ} {p : Fin n → ℤ}
    (hf : ∀ i, v (P.σ i) = v i)
    (hb : Tri v (fun i => (t^p i).val.val) b.val) :
    Tri v (fun i => (t^p (P.σ.symm i)).val.val) (twistMap P.σ P.g b).val := by
  have hf' (i) : v (P.σ.symm i) = v i := by rw [←hf (P.σ.symm i),Equiv.apply_symm_apply]
  intro i j hij
  rw [twist_entry,hb _ _ (by rwa [hf',hf'])]
  by_cases he : i=j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,((P.fixed _).mp (t^p (P.σ.symm i)).val.property).2]
  · rw [ite_eq_right (fun e => he (P.σ.symm.injective e)),map_zero,ite_eq_right he]

set_option maxHeartbeats 3000000 in
lemma tri_diff {b : (M E n)ˣ} {p : Fin n → ℤ}
    (hf : ∀ i, v (P.σ i) = v i) (hd : Digits P.F P.O t q) (ht : t.inv.val ∉ P.O)
    (hb : Tri v (fun i => (t^p i).val.val) b.val)
    (hb' : Tri v (fun i => (t^(-p i)).val.val) b.inv)
    (hz : ∀ i, (b⁻¹ * twistMap P.σ P.g b).val i i ∈ P.O ∧
              (b⁻¹ * twistMap P.σ P.g b).inv i i ∈ P.O) :
    High v 1 ((b⁻¹*twistMap P.σ P.g b).val - 1) := by
  have h₁ := hb'.mul (tri_tw P hf (p:=p) hb)
  have h₂ := (tri_tw P hf (p:=fun i => -p i) (b:=b⁻¹) hb').mul hb
  have he (i) : IntUnit P.O (t ^ (p (P.σ.symm i) - p i)) := by
    have h₁' := h₁ i i le_rfl
    have h₂' := h₂ i i le_rfl
    rw [ite_eq_left rfl] at h₁' h₂'
    dsimp only at h₁' h₂'
    constructor
    · rw [sub_eq_neg_add,zpow_add,Units.val_mul,Subfield.coe_mul,←h₁']
      exact (hz i).1
    · change ((t ^ (p (P.σ.symm i) - p i))⁻¹ : P.Fˣ).val.val ∈ P.O
      rw [←zpow_neg,neg_sub,sub_eq_neg_add,zpow_add,Units.val_mul,Subfield.coe_mul,←h₂']
      exact (hz i).2
  have ee : (fun i => (t^(-p i)).val.val * (t^p (P.σ.symm i)).val.val) =
      fun _ => (1 : E) := by
    funext i
    rw [←Subfield.coe_mul,←Units.val_mul,←zpow_add,←sub_eq_neg_add,
        hd.unit_power ht (he i),zpow_zero]
    rfl
  rw [ee] at h₁
  exact tri_stage.mp h₁


set_option maxHeartbeats 3000000 in
lemma side_cover [IsAlgClosed B] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP B p]
    (hG : model G w D) (hS : ∀ g, g ∈ G ↔ ICv.good P.S g)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w P.σ h)
    (hsG : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (P.σ i) (P.σ j) = x.val i j)
    (α : K →+* B) (j : B →+* E) (hj : P.ρ = j.comp α)
    (f : B →+* B) (hq : 1 < q) (hpw : ∀ z, f z = z^q) (hf' : ∀ z, P.f z = z^q)
    (hd : Digits P.F P.O t q) (hti : t.inv.val ∉ P.O)
    (W : PowerSeries K →+* E) (hi : Function.Injective W)
    (hW : ∀ z, W (PowerSeries.C z) = P.ρ z)
    (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z))
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (O : ValuationSubring E) (ho : P.O = O.toSubring)
    (hAO : P.A ⊓ P.O = W.range) (ht : W PowerSeries.X = t.val.val) :
    P.Cover w h t := by
  intro x
  obtain ⟨hx,hxa,hxf⟩ := (P.local_mem _).mp x.property
  obtain ⟨u,l,e,he,hu,hl⟩ := side_gauss P α j W hi hW hA O ho hAO hG hS hr t ht hx hxa
  let b := u * element P.F w e t
  let F := twistMap P.σ P.g
  change x.val = b*l at he
  have hfbl : F b * F l = b*l := by
    have he' : F x.val = x.val := hxf
    rwa [he,map_mul] at he'
  let z := b⁻¹*F b
  have hz : CartanInt P.S W z := by
    have heq : z = l*(F l)⁻¹ := by
      calc
        z = b⁻¹*(F b * F l)*(F l)⁻¹ := by dsimp [z];group
        _ = _ := by rw [hfbl];group
    rw [heq]
    exact cInt_mul P.good hl (cInt_inv P.good (cInt_tw P W hwg hl))
  have hb : Tri (grade w h) (fun i => (t^grade w e i).val.val) b.val := by
    change Tri (grade w h) (fun i => (t^grade w e i).val.val) (u.val * (element P.F w e t).val)
    simpa only [one_mul] using (tri_stage.mpr hu).mul (element_tri t w e h)
  have hb' : Tri (grade w h) (fun i => (t^(-grade w e i)).val.val) b.inv := by
    change Tri (grade w h) (fun i => (t^(-grade w e i)).val.val) ((element P.F w e t).inv * u.inv)
    simpa only [mul_one] using (element_inv_tri t w e h).mul
      (tri_stage.mpr (level_inv (x:=u) (by decide : (0:ℤ)<1) hu).1)
  have hrng (a) : ICv.coord z a ∈ P.A ⊓ P.O := by rw [hAO];exact hz.2 a
  have hzh := tri_diff P hf hd hti (p:=grade w e) hb hb' (fun i =>
    ⟨(hrng (true,i,i)).2,(hrng (false,i,i)).2⟩)
  have hzL : Layer P.Q (P.A ⊓ P.O) (grade w h) 1 z :=
    ⟨(P.good _).mpr hz.1,hzh,fun i j => hrng (true,i,j)⟩
  have frame := hG.fixed_frames p hS α j h P.σ hf hsG P.f f hq hf' hpw
  rw [←hj] at frame
  obtain ⟨y,hy,ey⟩ :=
    (frame.repair P.ringLang P.good hf P.stable P.const).lang (by decide : (0:ℤ)<1) hzL
  have hyi : CartanInt P.S W y := cInt_unip ((P.good _).mp hy.mem) hy.high (by
    rw [←hAO];exact hy.entry)
  have e1 : F (b*y) = b*y := by
    rw [map_mul]
    calc
      _ = b * (z * F y) := by dsimp [z];group
      _ = _ := by rw [show z * F y = y from ey]
  have eh : x.val = b*y*(y⁻¹*l) := by rw [he];group
  have e2 : F (y⁻¹*l) = y⁻¹*l := by
    change F x.val = x.val at hxf
    rw [eh,map_mul,e1] at hxf
    exact mul_left_cancel hxf
  obtain ⟨k,hk,ek⟩ := cInt_compact P W hAO (cInt_mul P.good (cInt_inv P.good hyi) hl) e2
  rw [←ek] at eh
  have hbH : b*y ∈ P.H := by
    rw [show b*y = x.val*k.val⁻¹ by rw [eh];group]
    exact P.H.mul_mem x.property (P.H.inv_mem k.property)
  refine ⟨⟨b*y,hbH⟩,e,?_,k,hk,Subtype.ext eh⟩
  simpa only [TopShape,Units.val_mul,mul_one,element_pow] using hb.mul (tri_stage.mpr hy.high)
end
end InnerFlag


namespace InnerFlag
noncomputable section
open SatakeData SatakeData.Reverse SatakeCount LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WN
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
  {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r} {q : ℕ}
  {D : Finset (Lattice r × Lattice r)} {h : Lattice r}
  (P : PlaceData K E n) {t s : P.Fˣ}

set_option maxHeartbeats 3000000 in
lemma exists_norm (hd : P.Diagonals w) (hg : model G w D)
    (ht : Digits P.F P.O t q) (hu : HasParameter P.F P.O t) (hc : P.Cover w h t)
    (v : Lattice r → ℂ) : ∃ φ, P.normSection w h t φ v := by
  let H := P.chart hd hg ht (parameter_inv hu) hc
  obtain ⟨C⟩ := H.coordinates
  refine ⟨fun x => v (C.idx (cls P.C x)).val,?_⟩
  intro x e hx k hk
  let i : Index w P.σ := ⟨e,P.stable_shape ht (parameter_inv hu) hx⟩
  have hh := H.read C (i:=i) ((shape_iff (P.torEl_val hd t i)).mp hx)
  have hc : cls P.C (x*k) = cls P.C x :=
    (QuotientGroup.eq.mpr (by rwa [inv_mul_cancel_left] : x⁻¹*(x*k) ∈ P.C)).symm
  rw [mul_inv_cancel_left] at hh
  change v (C.idx (cls P.C (x*k))).val = _
  rw [hc,hh.1]

set_option maxHeartbeats 3000000 in
lemma param_int (hu : HasParameter P.F P.O t) (hs : HasParameter P.F P.O s) :
    IntUnit P.O (t⁻¹*s) := by
  have aux {t s : P.Fˣ} (hu : HasParameter P.F P.O t) (hs : HasParameter P.F P.O s) :
      (t⁻¹*s).val.val ∈ P.O := by
    obtain ⟨y,hy,he⟩ := (hu s.val).mp ((hs s.val).mpr ⟨1,P.O.one_mem,(mul_one _).symm⟩)
    rw [Units.val_mul,Units.val_inv_eq_inv_val,he,inv_mul_cancel_left₀ t.ne_zero]
    exact hy
  refine ⟨aux hu hs,?_⟩
  change ((t⁻¹*s)⁻¹).val.val ∈ P.O
  rw [mul_inv_rev,inv_inv]
  exact aux hs hu

set_option maxHeartbeats 3000000 in
lemma shi (hd : P.Diagonals w) (ht : Digits P.F P.O t q)
    (hu : HasParameter P.F P.O t) (hs : HasParameter P.F P.O s)
    {x : P.H} {e : Lattice r} (hx : TopShape w h t.val.val x e) :
    ∃ k ∈ P.C, TopShape w h s.val.val (x*k) e := by
  let i : Index w P.σ := ⟨e,P.stable_shape ht (parameter_inv hu) hx⟩
  let k := P.torEl hd (t⁻¹*s) i
  refine ⟨k,P.compact_tor hd (param_int P hu hs) i,?_⟩
  have hk : Tri (grade w h) (fun j => ((t⁻¹*s)^grade w e j).val.val) k.val.val :=
    element_tri (t⁻¹*s) w e h
  have hh := Tri.mul hx hk
  have he (j : Fin n) : t.val.val ^ grade w e j * ((t⁻¹*s)^grade w e j).val.val =
      s.val.val ^ grade w e j := by
    rw [←element_pow,←Subfield.coe_mul,←Units.val_mul,←mul_zpow,mul_inv_cancel_left,element_pow]
  rw [funext he] at hh
  exact hh

set_option maxHeartbeats 3000000 in
lemma cover_change (hd : P.Diagonals w) (ht : Digits P.F P.O t q)
    (hu : HasParameter P.F P.O t) (hs : HasParameter P.F P.O s)
    (hc : P.Cover w h t) : P.Cover w h s := by
  intro x
  obtain ⟨b,e,hb,l,hl,he⟩ := hc x
  obtain ⟨k,hk,hk'⟩ := shi P hd ht hu hs hb
  exact ⟨_,e,hk',k⁻¹*l,P.C.mul_mem (P.C.inv_mem hk) hl,by rw [he];group⟩

set_option maxHeartbeats 3000000 in
lemma norm_change (hd : P.Diagonals w) (hs : Digits P.F P.O s q)
    (hu : HasParameter P.F P.O t) (hv : HasParameter P.F P.O s)
    {f : P.H → ℂ} {v : Lattice r → ℂ}
    (hf : P.normSection w h t f v) : P.normSection w h s f v := by
  intro x e hx l hl
  obtain ⟨k,hk,hk'⟩ := shi P hd hs hv hu hx
  simpa only [mul_assoc,mul_inv_cancel_left] using hf (x*k) e hk' (k⁻¹*l)
    (P.C.mul_mem (P.C.inv_mem hk) hl)
end
end InnerFlag

namespace InnerFlag
noncomputable section
open SatakeData SatakeData.Reverse LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WN
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)} {S : Set (MvPolynomial (Bi n) ℤ)}
    {x y : (M E n)ˣ} {W : PowerSeries K →+* E}

variable {T : Subgroup (M E n)ˣ}
set_option maxHeartbeats 3000000 in
lemma geom_dom [IsAlgClosed B] [IsAlgClosed K] {l:Type} [Field l] [IsAlgClosed l]
    {L:Subgroup (M l n)ˣ} {u : Fin n → Lattice r}
    (P : PlaceData K E n) (α:K→+*B) (θ:B→+*E) (hW:∀z,W (PowerSeries.C z)=P.ρ z)
    (hA:P.A = (Subfield.closure (Set.range W)).toSubring) (hg:model G w D)
    (hs:∀x, x∈G ↔ ICv.good P.S x) (hl:model L u (D.image Prod.swap)) (h:Lattice r)
    (t:Eˣ) (ht:W PowerSeries.X=t.val)
    (hgauss:∃ g d l : (M E n)ˣ, x = g*d*l ∧ CartanInt P.S W g ∧ CartanInt P.S W l ∧
      ICv.good P.S d ∧ WY.diag d.val ∧ (∀ i j, d.val i j ∈ P.A)) :
    ∃ (a : Lattice r) (g l : (M E n)ˣ), Dom D h a ∧ CartanInt P.S W g ∧
       CartanInt P.S W l ∧ x = g * diagUnit w a t * l := by
  obtain ⟨g,d,l',hx,hg',hl',hd,hdg,hm⟩ := hgauss
  rw [hA] at hm
  obtain ⟨a,hq⟩ := factor_diag θ hg hs hd hdg t ht hm
  obtain ⟨b,hb,y,hy,_,hrel⟩ := dominant hg hl h a
  letI := α.toAlgebra
  let A := Algebra.adjoin K (Set.range (ICv.coord y))
  haveI : Algebra.FiniteType K A :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  let η := A.val.toRingHom
  have inj : Function.Injective η := fun _ _ e => Subtype.ext e
  obtain ⟨z,hz⟩ := ICv.lift A y (fun p => Algebra.subset_adjoin (Set.mem_range_self p))
  have hgood : ICv.good P.S z := (SatakeData.reflect_good η inj z).mp (hz.symm ▸ (hs _).mp hy)
  obtain ⟨ψ,_⟩ := alg_specialization K A
  let Y := ICv.mp P.ρ (ICv.mp ψ z)
  have hY : CartanInt P.S W Y := cInt_const (ICv.go ψ hgood) P.ρ hW
  have hy' : Rel (grade w b) (grade w a) Y.val := by
    intro i j ne
    apply hrel i j
    intro he
    apply ne
    have hf : η (z.val i j) = y.val i j := congrArg (fun u : (M B n)ˣ => u.val i j) hz
    change P.ρ (ψ (z.val i j)) = 0
    rw [show z.val i j = 0 from inj (by rw [hf,he,map_zero]),map_zero,map_zero]
  have he : diagUnit w b t * Y = Y * diagUnit w a t := by
    apply Units.ext
    ext i j
    simp only [Units.val_mul,diagUnit,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases h0 : Y.val i j = 0
    · rw [h0,mul_zero,zero_mul]
    · rw [hy' i j h0,mul_comm]
  refine ⟨b,(g*(d*(diagUnit w a t)⁻¹))*Y⁻¹,Y*l',hb,
    cInt_mul P.good (cInt_mul P.good hg' hq) (cInt_inv P.good hY),
    cInt_mul P.good hY hl',?_⟩
  rw [hx,mul_assoc _ (diagUnit w b t),←mul_assoc (diagUnit w b t),he]
  group
end
end InnerFlag
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN SatakeLeading
variable {K E B k : Type} [Field K] [Field E] [Field B] [Field k] {n r : ℕ}
    {G : Subgroup (M B n)ˣ} {L : Subgroup (M k n)ˣ}
    {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ τ : Equiv.Perm (Fin n)} {h e a b : Lattice r}
set_option maxHeartbeats 3000000 in
private lemma perm_roots [IsAlgClosed B] (hg : model G w D)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    {A : Lattice r ≃ₗ[ℤ] Lattice r}
    (hA : ∀ e i, pairing (w i) (A e) = pairing (w (σ.symm i)) e) :
    ∃ s : ↥D ≃ ↥D, ∀ (d : ↥D) e, pairing (s d).val.1 (A e) = pairing d.val.1 e := by
  have hrot : ∀ x ∈ G, ∃ y ∈ G, y.val = rot σ.symm x.val := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hs _ hx
    refine ⟨y,hy,?_⟩
    ext i j
    simpa only [Equiv.apply_symm_apply,rot,Matrix.of_apply] using he (σ.symm i) (σ.symm j)
  have push (d : ↥D) : ∃ c : ↥D, ∀ e, pairing c.val.1 (A e) = pairing d.val.1 e := by
    obtain ⟨⟨h0,t,ht⟩,_,_⟩ := (hg.2.2.2.2.2.2 d.val.1 d.val.2).mp d.property
    have hl := pin_rot_lie σ.symm hrot ht
    obtain ⟨i,j,hij⟩ : ∃ i j, t i j ≠ 0 := by
      by_contra! hz
      exact ht.1 (Matrix.ext hz)
    have hn : i ≠ j := by
      intro e
      have he := ht.2.1 i j hij
      rw [e,sub_self] at he
      exact h0 he.symm
    have hnz : rot σ.symm t (σ i) (σ j) ≠ 0 := by
      simpa only [rot,Matrix.of_apply,Equiv.symm_apply_apply] using hij
    obtain ⟨b,hb⟩ := hg.root_of_entry hl (σ.injective.ne hn) hnz
    refine ⟨⟨(w (σ i) - w (σ j),b),hb⟩,?_⟩
    intro e
    change pairing (w (σ i) - w (σ j)) (A e) = _
    rw [pairing_sub,hA,hA,Equiv.symm_apply_apply,Equiv.symm_apply_apply,
      ←pairing_sub,ht.2.1 i j hij]
  choose f hf using push
  have hf' : Function.Injective f := by
    intro d c hdc
    apply hg.root_ext
    intro e
    rw [←hf d e,←hf c e,hdc]
  exact ⟨Equiv.ofBijective f ⟨hf',Finite.surjective_of_injective hf'⟩,hf⟩

set_option maxHeartbeats 3000000 in
lemma twist_dom [IsAlgClosed B] (hg : model G w D) (hl : model L u (D.image Prod.swap))
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (hp : ∀ i j, pairing (w (σ i)) (u (τ j)) = pairing (w i) (u j))
    (hf : StableDegree w σ h) (ha : Dom D h a) :
    ∃ b, Dom D h b ∧ ∀ i, grade w b (σ i) = grade w a i := by
  have hp' (i j) : pairing (w (σ.symm i)) (u (τ.symm j)) = pairing (w i) (u j) := by
    simpa only [Equiv.apply_symm_apply] using (hp (σ.symm i) (τ.symm j)).symm
  obtain ⟨A,hA⟩ := lattice_equiv hg hl σ.symm τ.symm hp'
  obtain ⟨s,hs'⟩ := perm_roots hg hs hA
  have hAh : A h = h := by
    apply hg.pair_ext
    intro i
    rw [hA]
    simpa only [Equiv.apply_symm_apply,grade] using (hf (σ.symm i)).symm
  refine ⟨A a,?_,?_⟩
  · intro d hd
    obtain ⟨hd',hdp⟩ := Finset.mem_filter.mp hd
    obtain ⟨c,hc⟩ := s.surjective ⟨d,hd'⟩
    have he (e) : pairing d.1 (A e) = pairing c.val.1 e := by
      simpa only [hc] using hs' c e
    have hr : 0 < pairing c.val.1 h := by rw [←he,hAh]; exact hdp
    rw [he]
    exact ha _ (Finset.mem_filter.mpr ⟨c.property,hr⟩)
  · intro i
    simp only [grade,hA,Equiv.symm_apply_apply]

set_option maxHeartbeats 3000000 in
lemma twist_cInt (P : PlaceData K E n) {W : PowerSeries K →+* E}
    (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z)) {x : (M E n)ˣ}
    (hx : CartanInt P.S W x) : CartanInt P.S W (twistMap P.σ P.g x) := by
  refine ⟨(P.good _).mp (P.stable _ ((P.good _).mpr hx.1)),?_⟩
  rintro ⟨b,i,j⟩
  obtain ⟨s,hs⟩ := hx.2 (b,P.σ.symm i,P.σ.symm j)
  refine ⟨PowerSeries.map P.f s,?_⟩
  rw [←hwg,hs]
  cases b <;> rfl

set_option maxHeartbeats 3000000 in
/-- Reduction of a geometric integral point; no Frobenius fixedness is needed. -/
lemma geometric_lift {S : Set (MvPolynomial (Bi n) ℤ)} (W : PowerSeries K →+* E)
    (hi : Function.Injective W) {x : (M E n)ˣ} (hx : CartanInt S W x) :
    ∃ Y : (M (PowerSeries K) n)ˣ, ICv.mp W Y = x ∧ ICv.good S Y := by
  choose a ea using (fun i j => show ∃ z, W z = x.val i j from hx.2 (true,i,j))
  choose b eb using (fun i j => show ∃ z, W z = x.inv i j from hx.2 (false,i,j))
  let A : M (PowerSeries K) n := Matrix.of a
  let C : M (PowerSeries K) n := Matrix.of b
  let r : M (PowerSeries K) n →+* M E n := W.mapMatrix
  have er : Function.Injective r := fun _ _ h =>
    Matrix.ext fun i j => hi (congrArg (fun m : M E n => m i j) h)
  have hA : r A = x.val := Matrix.ext ea
  have hC : r C = x.inv := Matrix.ext eb
  have ac : A * C = 1 := er (by rw [map_mul,hA,hC,x.val_inv,map_one])
  have ca : C * A = 1 := er (by rw [map_mul,hC,hA,x.inv_val,map_one])
  let Y : (M (PowerSeries K) n)ˣ := ⟨A,C,ac,ca⟩
  have hy : ICv.mp W Y = x := Units.ext hA
  refine ⟨Y,hy,(reflect_good W hi Y).mp ?_⟩
  rw [hy]
  exact hx.1

set_option maxHeartbeats 3000000 in
lemma geometric_orbit [IsAlgClosed B]
    (P : PlaceData K E n) (α : K →+* B) (W : PowerSeries K →+* E)
    (hi : Function.Injective W)
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (hO : P.A ⊓ P.O = W.range)
    (O : ValuationSubring E) (ho : P.O = O.toSubring)
    (hg : model G w D) (hS : ∀ x, x ∈ G ↔ ICv.good P.S x)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (hp : ∃ π : Equiv.Perm (Fin n), ∀ i, grade w a i = grade w b (π i))
    (t : Eˣ) (ht : W PowerSeries.X = t.val) (ht' : t.val⁻¹ ∉ P.O)
    {x y : (M E n)ˣ} (hx : CartanInt P.S W x) (hy : CartanInt P.S W y)
    (he : diagUnit w a t = x * diagUnit w b t * y) : Orbit G w b a := by
  obtain ⟨Y,hY,hY'⟩ := geometric_lift W hi hx
  let φ := α.comp PowerSeries.constantCoeff
  let z := ICv.mp φ Y
  have hz : z ∈ G := (hS z).mpr (ICv.go φ hY')
  have hs (a : Lattice r) : StableDegree w 1 a := fun _ => rfl
  have hz' : twistMap 1 (RingHom.id B) z = z := by
    apply Units.ext
    ext i j
    rfl
  suffices hh : ∀ c : ℤ, ∃ f : ↥(lowSet (grade w a) c) → Fin n,
      (∀ i, grade w b (f i) ≤ c) ∧ (z.val.submatrix Subtype.val f).det ≠ 0 by
    obtain ⟨p,hp,hn,_,hm⟩ := witness hg hr (hs _) (hs b) (hs a) hz _ hz' hp hh
    exact ⟨p,hp,hn,hm⟩
  have mem (s : E) : s ∈ P.O ↔ s ∈ O := by rw [ho];rfl
  have wm {s : E} (hs : s ∈ W.range) : s ∈ O := by
    rw [←hO] at hs
    exact (mem _).mp hs.2
  have hto : t.val ∈ O := wm ⟨PowerSeries.X,ht⟩
  have hm (e : Lattice r) :
      (diagUnit w e t).val = Matrix.diagonal (fun i => t.val ^ grade w e i) := by
    change Matrix.diagonal (fun i => (t^grade w e i).val) = _
    simp only [Units.val_zpow_eq_zpow_val]
  have hmul : (diagUnit w a t).val =
      x.val * Matrix.diagonal (fun i => t.val ^ grade w b i) * y.val := by
    rw [←hm,he]
    rfl
  have htri (i j) (_ : grade w h i ≤ grade w h j) :
      (diagUnit w a t).val i j = if i = j then t.val ^ grade w a i else 0 := by
    rw [hm,Matrix.diagonal_apply]
  intro c
  obtain ⟨j,_,hj,hu,hn⟩ := cut_minor O t.val t.ne_zero (fun h => ht' ((mem _).mpr h))
    hto (grade w b) (grade w a) (grade w h) (diagUnit w a t).val x y
    (fun i j => wm (hx.2 (true,i,j))) (fun i j => wm (hy.2 (true,i,j))) hmul htri hp c
  refine ⟨j,hj,?_⟩
  have hv : Y.val.map W = x.val := congrArg Units.val hY
  let d := (Y.val.submatrix Subtype.val j).det
  have hd : W d = (x.val.submatrix Subtype.val j).det := by
    unfold d
    rw [RingHom.map_det_submatrix,hv]
  have hne := reduce_nonzero P W hi hA hO φ d
    (by rw [hd]; exact (mem _).mpr hu) (by rwa [hd])
  unfold d at hne
  rw [RingHom.map_det_submatrix] at hne
  exact hne
open InnerFlag

set_option maxHeartbeats 3000000 in
theorem cartan_stable [IsAlgClosed B] [IsAlgClosed k]
    (P : PlaceData K E n) (α : K →+* B) (W : PowerSeries K →+* E)
    (hi : Function.Injective W) (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z))
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (hO : P.A ⊓ P.O = W.range)
    (O : ValuationSubring E) (ho : P.O = O.toSubring)
    (hg : model G w D) (hl : model L u (D.image Prod.swap))
    (hS : ∀ x, x ∈ G ↔ ICv.good P.S x)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (P.σ i) (P.σ j) = x.val i j)
    (hp : ∀ i j, pairing (w (P.σ i)) (u (τ j)) = pairing (w i) (u j))
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w P.σ h)
    (t : Eˣ) (ht : W PowerSeries.X = t.val) (ht' : t.val⁻¹ ∉ P.O)
    {x g l : (M E n)ˣ} (hx : twistMap P.σ P.g x = x) (ha : Dom D h a)
    (h1 : CartanInt P.S W g) (h2 : CartanInt P.S W l)
    (he : x = g * diagUnit w a t * l) :
    StableDegree w P.σ a ∧ twistMap P.σ P.g (diagUnit w a t) = diagUnit w a t := by
  obtain ⟨b,hb,hba⟩ := twist_dom hg hl hs hp hf ha
  have hto : P.g t.val = t.val := by rw [←ht,hwg,PowerSeries.map_X]
  have hd : twistMap P.σ P.g (diagUnit w a t) = diagUnit w b t := by
    apply Units.ext
    ext i j
    obtain ⟨i,rfl⟩ := P.σ.surjective i
    obtain ⟨j,rfl⟩ := P.σ.surjective j
    rw [twist_entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    change P.g (Matrix.diagonal (fun k => (t^grade w a k).val) i j) =
      Matrix.diagonal (fun k => (t^grade w b k).val) (P.σ i) (P.σ j)
    by_cases he' : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,hba,Units.val_zpow_eq_zpow_val,
        map_zpow₀,hto]
    rw [Matrix.diagonal_apply_ne _ he',Matrix.diagonal_apply_ne _ (P.σ.injective.ne he'),map_zero]
  have hleft := cInt_mul P.good (cInt_inv P.good h1) (twist_cInt P hwg h1)
  have hright := cInt_mul P.good (twist_cInt P hwg h2) (cInt_inv P.good h2)
  have hdiag : diagUnit w a t =
      (g⁻¹ * twistMap P.σ P.g g) * diagUnit w b t * (twistMap P.σ P.g l * l⁻¹) := by
    calc
      _ = g⁻¹ * x * l⁻¹ := by rw [he];group
      _ = g⁻¹ * twistMap P.σ P.g x * l⁻¹ := by rw [hx]
      _ = _ := by rw [he,map_mul,map_mul,hd];group
  have hperm : ∃ π : Equiv.Perm (Fin n), ∀ i, grade w a i = grade w b (π i) :=
    ⟨P.σ,fun i => (hba i).symm⟩
  have hor := geometric_orbit P α W hi hA hO O ho hg hS hr hperm t ht ht' hleft hright hdiag
  have e := dominant_unique hg hl hr hb ha hor
  subst b
  exact ⟨hba,hd⟩
end SatakeData.Reverse
end
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WG LiuWeyl.WC LiuWeyl.WY LiuWeyl.WN
variable {K : Type} [Field K] {n r : ℕ} {G : Set (M K n)} {v : Fin n → ℤ}
/-- Coordinate of a rational map regular on the big cell. -/
private def CellRep (v : Fin n → ℤ) (f : M K n → K) : Prop :=
  ∃ p q : WG.P K n, ∀ x : M K n, OpenCell v x →
    ev x q ≠ 0 ∧ ev x p = f x * ev x q

set_option maxHeartbeats 3000000 in
private lemma cell_C (v : Fin n → ℤ) (a : K) : CellRep v (fun _ => a) := by
  refine ⟨MvPolynomial.C a,1,?_⟩
  intro x _
  simp [ev]

set_option maxHeartbeats 3000000 in
private lemma cell_add {f g : M K n → K} (h : CellRep v f) (k : CellRep v g) :
    CellRep v (fun x => f x + g x) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨r,s,k⟩ := k
  refine ⟨p*s + r*q,q*s,?_⟩
  intro x hx
  rw [map_add,map_mul,map_mul,map_mul,(h x hx).2,(k x hx).2]
  exact ⟨mul_ne_zero (h x hx).1 (k x hx).1, by ring⟩

set_option maxHeartbeats 3000000 in
private lemma cell_mul {f g : M K n → K} (h : CellRep v f) (k : CellRep v g) :
    CellRep v (fun x => f x * g x) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨r,s,k⟩ := k
  refine ⟨p*r,q*s,?_⟩
  intro x hx
  rw [map_mul,map_mul,(h x hx).2,(k x hx).2]
  exact ⟨mul_ne_zero (h x hx).1 (k x hx).1, by ring⟩

set_option maxHeartbeats 3000000 in
private lemma cell_reduce (v : Fin n → ℤ) (i j : Fin n) :
    CellRep v (fun x : M K n => reduce v x i j) := by
  by_cases he : v j ≤ v i
  · let a := principal v i (genericMatrix K n)
    let r : Cut v i := ⟨i,le_rfl⟩
    let s : Cut v i := ⟨j,he⟩
    refine ⟨a.adjugate r s,a.det,?_⟩
    intro x hx
    let φ := (ev (k:=K) x).toRingHom
    have hme : φ.mapMatrix a = principal v i x := by
      change principal v i ((ev (k:=K) x).mapMatrix (genericMatrix K n)) = _
      rw [generic_eval]
    have hd : ev x a.det = (principal v i x).det :=
      (φ.map_det a).trans (congrArg Matrix.det hme)
    have hm : ev x (a.adjugate r s) = (principal v i x).adjugate r s :=
      congrArg (fun z : Matrix (Cut v i) (Cut v i) K => z r s)
        ((φ.map_adjugate a).trans (congrArg Matrix.adjugate hme))
    rw [hd,hm]
    refine ⟨(hx i).ne_zero,?_⟩
    change _ = (if h : v j ≤ v i then
      (principal v i x)⁻¹ ⟨i,le_rfl⟩ ⟨j,h⟩ else 0) * _
    rw [dite_eq_left he,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,
      mul_comm _ (principal v i x).det,←mul_assoc,mul_inv_cancel₀ (hx i).ne_zero,one_mul]
  · simpa only [reduce,Matrix.of_apply,dite_eq_right he] using cell_C v (0 : K)

private def levMap (v : Fin n → ℤ) (x : M K n) := WC.ray v (reduce v x) 0

set_option maxHeartbeats 3000000 in
private lemma cell_poly (v : Fin n → ℤ) (p : WG.P K n) :
    CellRep v (fun x : M K n => ev (levMap v x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [ev] using cell_C v a
  | add p q hp hq =>
    simp only [map_add]
    exact cell_add hp hq
  | mul_X p i hp =>
    simp only [map_mul]
    apply cell_mul hp
    simp only [ev,MvPolynomial.aeval_X,coords,levMap,WC.ray,Matrix.of_apply]
    exact cell_mul (cell_reduce _ _ _) (cell_C _ _)

set_option maxHeartbeats 3000000 in
private lemma proj_levi [Infinite K] (h : GroupData G) (hc : WG.closed G) (hw : co G v)
    {x : M K n} (hx : x ∈ G) (ho : OpenCell v x) : levMap v x ∈ levi G v := by
  have hu := (h.group x hx).1
  have hh := reduce_high v x
  have hl := reduce_lower ho
  have he : reduce v x = reduce v x * x * x⁻¹ := factor_eq hu rfl
  have hm : reduce v x ∈ G := by
    rw [he]
    exact prodG h (hc _ hl.unit (triangular_point h hw _ _ _ (rational_point hx)
      hu hh hl rfl)) (h.group _ hx).2.1
  refine ⟨ray_limit h hc hw hm hh,?_⟩
  intro i j hij
  change reduce v x i j * 0 ^ (v i - v j).toNat = 0
  rcases lt_or_gt_of_ne hij with e|e
  · rw [hh i j (sub_neg.mpr e),zero_mul]
  rw [zero_pow (by omega : (v i - v j).toNat ≠ 0),mul_zero]

set_option maxHeartbeats 3000000 in
private lemma proj_surj [Infinite K] (h : GroupData G) (v : Fin n → ℤ)
    {x : M K n} (hx : x ∈ levi G v) : ∃ y ∈ G, OpenCell v y ∧ levMap v y = x := by
  let y := x⁻¹
  have hy : y ∈ levi G v := ((levi_group h v).group _ hx).2.1
  have hh : High v 0 y := fun i j he => hy.2 i j (sub_neg.mp he).ne
  have hu := (h.group _ hy.1).1
  have ho := minor_ne.mp (hh.minor_unit hu)
  have he : reduce v y * y = 1 := by
    have hh' := (reduce_high v y).mul hh
    ext i j
    by_cases e : v j ≤ v i
    · exact reduce_lower ho i j e
    · rw [hh' i j (by omega),Matrix.one_apply_ne (fun he => by subst j;omega)]
  have hm : reduce v y = x := by
    rw [factor_eq hu he,Matrix.one_mul]
    exact Matrix.nonsing_inv_nonsing_inv x (h.det hx.1)
  refine ⟨y,hy.1,ho,?_⟩
  ext i j
  change reduce v y i j * 0 ^ (v i - v j).toNat = x i j
  rw [hm]
  by_cases e : v i = v j
  · rw [e,sub_self,Int.toNat_zero,pow_zero,mul_one]
  rw [hx.2 i j e,zero_mul]

set_option maxHeartbeats 3000000 in
lemma irred_levi [Infinite K] (h : GroupData G) (hc : WG.closed G) (hi : irred G)
    (hw : co G v) : irred (levi G v) := by
  intro f g hz
  obtain ⟨a,b,hab⟩ := cell_poly v f
  obtain ⟨c,d,hcd⟩ := cell_poly v g
  have hne : ¬ WG.zero G (cellPoly v 1) := by
    intro he
    have h1 := he _ h.one
    rw [←ev_self,minor_ev,minor_one] at h1
    exact one_ne_zero h1
  have ha : WG.zero G (a*c) := by
    apply irr_cut hi hne
    rintro x ⟨hx,hx'⟩
    rw [minor_ev] at hx'
    have ho := minor_ne.mp hx'
    have he := hz _ (proj_levi h hc hw hx ho)
    rw [←ev_self,map_mul] at he
    rw [←ev_self,map_mul,(hab x ho).2,(hcd x ho).2,mul_mul_mul_comm,he,zero_mul]
  rcases hi _ _ ha with ha|ha
  · left
    intro x hx
    obtain ⟨y,hy,ho,rfl⟩ := proj_surj h v hx
    have he := ha _ hy
    rw [←ev_self,(hab y ho).2] at he
    rw [←ev_self]
    exact (mul_eq_zero.mp he).resolve_right (hab y ho).1
  · right
    intro x hx
    obtain ⟨y,hy,ho,rfl⟩ := proj_surj h v hx
    have he := ha _ hy
    rw [←ev_self,(hcd y ho).2] at he
    rw [←ev_self]
    exact (mul_eq_zero.mp he).resolve_right (hcd y ho).1

open EnvB

set_option maxHeartbeats 3000000 in
private lemma prime_pts (H : Subgroup (M K n)ˣ) (hi : irred (mats H)) :
    (vanI (pts H)).IsPrime := by
  let F := fun (p : MvPolynomial (Bi n) K) (x : M K n) =>
    MvPolynomial.eval (coord x x⁻¹) p
  have ef (p : MvPolynomial (Bi n) K) (a : (M K n)ˣ) :
      F p a.val = MvPolynomial.aeval (ICv.coord a) p := by
    rw [MvPolynomial.aeval_eq_eval]
    unfold F
    rw [Matrix.inv_eq_right_inv a.val_inv]
    rfl
  have ep (p : MvPolynomial (Bi n) K) (hz : ∀ x ∈ mats H, F p x = 0) :
      p ∈ vanI (pts H) := by
    apply memV.mpr
    rintro _ ⟨a,ha,rfl⟩
    rw [←ef]
    exact hz _ (mats_mem ha)
  constructor
  · intro he
    have h1 : (1 : MvPolynomial (Bi n) K) ∈ vanI (pts H) := by rw [he]; trivial
    have h0 := memV.mp h1 _ ⟨1,H.one_mem,rfl⟩
    rw [map_one] at h0
    exact one_ne_zero h0
  · intro p q he
    apply Or.imp (ep p) (ep q)
    apply irred_rational hi (fun _ hx => (group H).det hx) (rat_eval p) (rat_eval q)
    rintro _ ⟨a,ha,rfl⟩
    change F p a.val * F q a.val = 0
    rw [ef,ef,←map_mul]
    exact memV.mp he _ ⟨a,ha,rfl⟩

private def levGroup [Infinite K] (H : Subgroup (M K n)ˣ) (v : Fin n → ℤ) :
    Subgroup (M K n)ˣ where
  carrier := {x | x ∈ H ∧ block v x.val}
  one_mem' := ⟨H.one_mem,(levi_group (group H) v).one.2⟩
  mul_mem' := by
    intro x y hx hy
    exact ⟨H.mul_mem hx.1 hy.1,
      (prodG (levi_group (group H) v) (x:=x.val) (y:=y.val)
        ⟨mats_mem hx.1,hx.2⟩ ⟨mats_mem hy.1,hy.2⟩).2⟩
  inv_mem' := by
    intro x hx
    refine ⟨H.inv_mem hx.1,?_⟩
    change block v x.inv
    rw [←Matrix.inv_eq_right_inv x.val_inv]
    exact ((levi_group (group H) v).group x.val ⟨mats_mem hx.1,hx.2⟩).2.1.2

set_option maxHeartbeats 3000000 in
private lemma mats_lev [Infinite K] (H : Subgroup (M K n)ˣ) (v : Fin n → ℤ) :
    mats (levGroup H v) = levi (mats H) v := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨mats_mem hz.1,hz.2⟩
  · rintro ⟨⟨z,hz,rfl⟩,hb⟩
    exact ⟨z,⟨hz,hb⟩,rfl⟩

set_option maxHeartbeats 3000000 in
private lemma lev_equations [Infinite K] {H : Subgroup (M K n)ˣ}
    {S : Set (MvPolynomial (Bi n) ℤ)} (hm : ∀ x, x ∈ H ↔ ICv.good S x)
    (v : Fin n → ℤ) : ∃ R : Set (MvPolynomial (Bi n) ℤ),
      ∀ x, x ∈ levGroup H v ↔ ICv.good R x := by
  refine ⟨S ∪ {p | ∃ i j, v i ≠ v j ∧ p = MvPolynomial.X (true,i,j)},?_⟩
  intro x
  have hev (i j) : ICv.ev x (MvPolynomial.X (true,i,j)) = x.val i j := by
    rw [ICv.ev,MvPolynomial.eval₂_X]
    rfl
  constructor
  · intro hx p hp
    rcases hp with h|⟨i,j,hij,rfl⟩
    · exact (hm x).mp hx.1 p h
    · exact (hev i j).trans (hx.2 i j hij)
  · intro hx
    exact ⟨(hm x).mpr (fun p hp => hx p (Or.inl hp)),
      fun i j hij => (hev i j).symm.trans (hx _ (Or.inr ⟨i,j,hij,rfl⟩))⟩

set_option maxHeartbeats 3000000 in
theorem levi_lang [IsAlgClosed K] {H : Subgroup (M K n)ˣ}
    (hirr : WG.irred (mats H)) (hcl : WG.closed (mats H))
    {S : Set (MvPolynomial (Bi n) ℤ)} (hm : ∀ x, x ∈ H ↔ ICv.good S x)
    {v : Fin n → ℤ} (hv : co (mats H) v)
    {σ : Equiv.Perm (Fin n)} (hs : ∀ i, v (σ i) = v i)
    (f : K →+* K) (p m : ℕ) [ExpChar K p] (hq : 1 < p ^ m) (hf : ∀ x, f x = x ^ (p ^ m))
    (hst : ∀ g ∈ H, twistMap σ f g ∈ H) (x : (M K n)ˣ) (hx : x ∈ H)
    (hb : block v x.val) : ∃ y ∈ H, block v y.val ∧ x * twistMap σ f y = y := by
  let L := levGroup H v
  have hi : irred (mats L) := by
    rw [show L = _ from rfl,mats_lev]
    exact irred_levi (group H) hcl hirr hv
  have hprime : (vanI (pts L)).IsPrime := prime_pts L hi
  have hl : ∀ a ∈ L, twistMap σ f a ∈ L := by
    intro a ha
    refine ⟨hst a ha.1,?_⟩
    intro i j hij
    change f (a.val (σ.symm i) (σ.symm j)) = 0
    have hs' (k) : v (σ.symm k) = v k := by rw [←hs (σ.symm k),Equiv.apply_symm_apply]
    rw [ha.2 _ _ (by rwa [hs',hs']),map_zero]
  obtain ⟨R,hR⟩ := lev_equations hm v
  have he : f = iterateFrobenius K p m := RingHom.ext hf
  subst f
  obtain ⟨z,hz,he⟩ := ITw.langC hR p m hq σ hl x ⟨hx,hb⟩
  have hz' := L.inv_mem hz
  refine ⟨z⁻¹,hz'.1,hz'.2,?_⟩
  change x * ITw.sh σ (iterateFrobenius K p m) z⁻¹ = z⁻¹
  rw [map_inv,he,mul_inv_rev,mul_inv_cancel_left]
end SatakeData.Reverse
end

namespace SatakeData.Reverse.CL
noncomputable section
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC

abbrev PS (K : Type) [Field K] := PowerSeries K
abbrev Mat (K : Type) [Field K] (n : ℕ) := Matrix (Fin n) (Fin n) (PS K)
variable {K E : Type} [Field K] [Field E] {n : ℕ} {v : Fin n → ℤ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {a b : ℤ} {X Y : Mat K n} {x y : (Mat K n)ˣ}

def deg (v : Fin n → ℤ) (i j : Fin n) (r : ℕ) : ℤ := 2 * (r:ℤ) - v i + v j

def High (v : Fin n → ℤ) (m : ℤ) (X : Mat K n) :=
  ∀ i j r, deg v i j r < m → PowerSeries.coeff r (X i j) = 0

def Safe (v : Fin n → ℤ) (X : Mat K n) :=
  ∀ i j (r : ℕ), (r:ℤ) < v i - v j → PowerSeries.coeff r (X i j) = 0

set_option maxHeartbeats 3000000 in
theorem Safe.hi (hx : Safe v X) : High v 0 X := by
  intro i j r h
  apply hx
  unfold deg at h
  omega

set_option maxHeartbeats 3000000 in
theorem High.mono (hx : High v a X) (h : b ≤ a) : High v b X :=
  fun i j r hr => hx i j r (hr.trans_le h)

set_option maxHeartbeats 3000000 in
lemma High.zero (v : Fin n → ℤ) (m : ℤ) : High v m (0 : Mat K n) := by
  intro i j r _
  simp

set_option maxHeartbeats 3000000 in
theorem Safe.one (v : Fin n → ℤ) : Safe v (1 : Mat K n) := by
  intro i j r h
  have hn : i ≠ j := by rintro rfl;omega
  rw [Matrix.one_apply_ne hn,map_zero]

set_option maxHeartbeats 3000000 in
theorem High.add (hx : High v a X) (hy : High v a Y) : High v a (X+Y) := by
  intro i j r h
  rw [Matrix.add_apply,map_add,hx i j r h,hy i j r h,zero_add]

set_option maxHeartbeats 3000000 in
theorem High.sub (hx : High v a X) (hy : High v a Y) : High v a (X-Y) := by
  intro i j r h
  rw [Matrix.sub_apply,map_sub,hx i j r h,hy i j r h,sub_zero]

set_option maxHeartbeats 3000000 in
theorem High.neg (hx : High v a X) : High v a (-X) := by
  intro i j r h
  rw [Matrix.neg_apply,map_neg,hx i j r h,neg_zero]

set_option maxHeartbeats 3000000 in
theorem High.mul (hx : High v a X) (hy : High v b Y) : High v (a+b) (X*Y) := by
  intro i j r h
  rw [Matrix.mul_apply,map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases e : deg v i k p.1 < a
  · rw [hx _ _ _ e,zero_mul]
  have l : deg v k j p.2 < b := by unfold deg at *;omega
  rw [hy _ _ _ l,mul_zero]

set_option maxHeartbeats 3000000 in
theorem Safe.mul (hx : Safe v X) (hy : Safe v Y) : Safe v (X*Y) := by
  intro i j r h
  rw [Matrix.mul_apply,map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases e : (p.1:ℤ) < v i - v k
  · rw [hx _ _ _ e,zero_mul]
  rw [hy k j p.2 (by omega),mul_zero]

def piece (v : Fin n → ℤ) (m : ℤ) (X : Mat K n) : M K n :=
  Matrix.of fun i j =>
    let d := (m + v i - v j).toNat / 2
    if deg v i j d = m then PowerSeries.coeff d (X i j) else 0

set_option maxHeartbeats 3000000 in
theorem piece_height (i j : Fin n) (r : ℕ) (h : deg v i j r = a) (X : Mat K n) :
    piece v a X i j = PowerSeries.coeff r (X i j) := by
  have h' : (a + v i - v j).toNat / 2 = r := by unfold deg at *;omega
  simp only [piece,Matrix.of_apply,h',ite_eq_left h]

set_option maxHeartbeats 3000000 in
theorem piece_add (v : Fin n → ℤ) (m : ℤ) (X Y : Mat K n) :
    piece v m (X+Y) = piece v m X + piece v m Y := by
  ext i j
  simp [piece];split <;> simp

set_option maxHeartbeats 3000000 in
theorem piece_sub (v : Fin n → ℤ) (m : ℤ) (X Y : Mat K n) :
    piece v m (X-Y) = piece v m X - piece v m Y := by
  ext i j
  simp [piece];split <;> simp

set_option maxHeartbeats 3000000 in
theorem High.higher (hx : High v (a+1) X) : piece v a X = 0 := by
  ext i j
  simp only [piece,Matrix.of_apply,Matrix.zero_apply]
  split
  · exact hx _ _ _ (by omega)
  · rfl

set_option maxHeartbeats 3000000 in
theorem High.next (hx : High v a X) (h : piece v a X = 0) : High v (a+1) X := by
  intro i j r hr
  by_cases h' : deg v i j r < a
  · exact hx i j r h'
  rw [←piece_height i j r (by omega : deg v i j r = a),h,Matrix.zero_apply]

def Good (S : Set (MvPolynomial (Bi n) ℤ)) (v : Fin n → ℤ) (x : (Mat K n)ˣ) :=
  ICv.good S x ∧ Safe v x.val ∧ Safe v x.inv

def Layer (S : Set (MvPolynomial (Bi n) ℤ)) (v : Fin n → ℤ) (m : ℤ) (x : (Mat K n)ˣ) :=
  Good S v x ∧ High v m (x.val-1)

structure RingData (K : Type) [Field K] (S : Set (MvPolynomial (Bi n) ℤ)) (v : Fin n → ℤ) :
    Prop where
  one : ICv.good S (1 : (Mat K n)ˣ)
  mul : ∀ x y : (Mat K n)ˣ, ICv.good S x → ICv.good S y → ICv.good S (x*y)
  inv : ∀ x : (Mat K n)ˣ, ICv.good S x → ICv.good S x⁻¹
  tor : ∀ c : Kˣ, ∃ x : (Mat K n)ˣ, ICv.good S x ∧
    x.val = Matrix.diagonal (fun i => PowerSeries.C (c.val ^ v i)) ∧
    x.inv = Matrix.diagonal (fun i => PowerSeries.C (c.val ^ (-v i)))

set_option maxHeartbeats 3000000 in
theorem Good.one (d : RingData K S v) : Good S v (1 : (Mat K n)ˣ) :=
  ⟨d.one,Safe.one _,Safe.one _⟩

set_option maxHeartbeats 3000000 in
theorem Good.mul (d : RingData K S v) (hx : Good S v x) (hy : Good S v y) : Good S v (x*y) :=
  ⟨d.mul _ _ hx.1 hy.1,hx.2.1.mul hy.2.1,hy.2.2.mul hx.2.2⟩

set_option maxHeartbeats 3000000 in
theorem Good.inv (d : RingData K S v) (hx : Good S v x) : Good S v x⁻¹ :=
  ⟨d.inv _ hx.1,hx.2.2,hx.2.1⟩

set_option maxHeartbeats 3000000 in
theorem Layer.one (d : RingData K S v) (a : ℤ) : Layer S v a (1 : (Mat K n)ˣ) :=
  ⟨Good.one d,by rw [Units.val_one,sub_self];exact High.zero _ _⟩

set_option maxHeartbeats 3000000 in
theorem Layer.mul (hx : Layer S v a x) (hy : Layer S v a y) (d : RingData K S v) :
    Layer S v a (x*y) := by
  refine ⟨hx.1.mul d hy.1,?_⟩
  have hh := hx.2.mul hy.1.2.1.hi
  rw [add_zero,sub_mul,one_mul] at hh
  simpa only [Units.val_mul,sub_add_sub_cancel] using hh.add hy.2

set_option maxHeartbeats 3000000 in
theorem Layer.inv (hx : Layer S v a x) (d : RingData K S v) : Layer S v a x⁻¹ := by
  refine ⟨hx.1.inv d,?_⟩
  have hh := hx.1.2.2.hi.mul hx.2
  rw [zero_add,mul_sub,x.inv_val,mul_one] at hh
  exact show High v a (x.inv-1) from (by rw [←neg_sub];exact hh.neg)

def lead (v : Fin n → ℤ) (a : ℤ) (x : (Mat K n)ˣ) : M K n := piece v a (x.val-1)

set_option maxHeartbeats 3000000 in
theorem Layer.lead_mul (hx : Layer S v a x) (hy : Layer S v a y) (ha : 0<a) :
    lead v a (x*y) = lead v a x + lead v a y := by
  have hh := ((hx.2.mul hy.2).mono (by omega : a+1 ≤ a+a)).higher
  have he : (x.val-1)*(y.val-1) = ((x*y).val-1)-((x.val-1)+(y.val-1)) := by
    rw [Units.val_mul];noncomm_ring
  rw [he,piece_sub,piece_add,sub_eq_zero] at hh
  exact hh

def scaleMat (v : Fin n → ℤ) (c : Kˣ) (X : Mat K n) : Mat K n :=
  Matrix.diagonal (fun i => PowerSeries.C (c.val ^ (-v i))) *
  (PowerSeries.rescale (c.val ^ 2)).mapMatrix X *
  Matrix.diagonal (fun i => PowerSeries.C (c.val ^ v i))

set_option maxHeartbeats 3000000 in
theorem scale_coeff (v : Fin n → ℤ) (c : Kˣ) (X : Mat K n) (i j : Fin n) (r : ℕ) :
    PowerSeries.coeff r (scaleMat v c X i j) =
      c.val ^ deg v i j r * PowerSeries.coeff r (X i j) := by
  rw [scaleMat,Matrix.mul_diagonal,Matrix.diagonal_mul,PowerSeries.coeff_mul_C,
    PowerSeries.coeff_C_mul]
  change _ * PowerSeries.coeff r (PowerSeries.rescale (c.val ^ 2) (X i j)) * _ = _
  rw [PowerSeries.coeff_rescale,deg,sub_eq_add_neg,zpow_add₀ c.ne_zero,
    zpow_add₀ c.ne_zero,←pow_mul,show (2 : ℤ) * ↑r = ((2*r:ℕ) : ℤ) by simp, zpow_natCast]
  ring

set_option maxHeartbeats 3000000 in
theorem Layer.scale (d : RingData K S v) (hx : Layer S v a x) (c : Kˣ) :
    ∃ y, Layer S v a y ∧ lead v a y = c.val ^ a • lead v a x := by
  obtain ⟨z,hz,hzv,hzi⟩ := d.tor c
  let r := PowerSeries.rescale (c.val^2)
  let y := z⁻¹ * ICv.mp r x * z
  have hsv : y.val = scaleMat v c x.val := by
    change z.inv * r.mapMatrix x.val * z.val = _
    rw [hzv,hzi];rfl
  have hsi : y.inv = scaleMat v c x.inv := by
    change z.inv * (r.mapMatrix x.inv * z.val) = _
    rw [hzv,hzi,←mul_assoc];rfl
  have hs : y.val - 1 = scaleMat v c (x.val-1) := by
    change z.inv * r.mapMatrix x.val * z.val - 1 = _
    have he : z.inv * r.mapMatrix (x.val-1) * z.val = scaleMat v c (x.val-1) := by
      rw [hzv,hzi];rfl
    rw [←he,map_sub,map_one,mul_sub,sub_mul,mul_one,z.inv_val]
  refine ⟨y,⟨⟨d.mul _ _ (d.mul _ _ (d.inv _ hz) (ICv.go r hx.1.1)) hz,?_,?_⟩,?_⟩,?_⟩
  · rw [hsv]
    intro i j r hr
    rw [scale_coeff,hx.1.2.1 _ _ _ hr,mul_zero]
  · rw [hsi]
    intro i j r hr
    rw [scale_coeff,hx.1.2.2 _ _ _ hr,mul_zero]
  · rw [hs]
    intro i j r hr
    rw [scale_coeff,hx.2 _ _ _ hr,mul_zero]
  · ext i j
    simp only [lead,hs,piece,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
    split
    · rename_i he
      rw [scale_coeff,he]
    · rw [mul_zero]

set_option maxHeartbeats 3000000 in
lemma lead_one (v : Fin n → ℤ) (a : ℤ) : lead v a (1 : (Mat K n)ˣ) = 0 := by
  ext i j
  simp [lead,piece]

def weights [IsAlgClosed K] (d : RingData K S v) (ha : 0 < a) : Submodule K (M K n) :=
  { add_mem' := by
      rintro A B ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨x*y,hx.mul hy d,hx.lead_mul hy ha⟩
    carrier := {A | ∃ x, Layer S v a x ∧ lead v a x = A}
    zero_mem' := ⟨1,Layer.one d _,lead_one _ _⟩
    smul_mem' := by
      rintro k A ⟨x,hx,rfl⟩
      by_cases h : k=0
      · rw [h,zero_smul];exact ⟨1,Layer.one d _,lead_one _ _⟩
      obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq k (show 0 < a.toNat by omega)
      have hn : c ≠ 0 := by
        rintro rfl
        rw [zero_pow (by omega : a.toNat ≠ 0)] at hc
        exact h hc.symm
      obtain ⟨y,hy,hy'⟩ := hx.scale d (Units.mk0 c hn)
      refine ⟨y,hy,?_⟩
      rw [hy',Units.val_mk0,←hc,←zpow_natCast,Int.toNat_of_nonneg ha.le] }

variable {σ : Equiv.Perm (Fin n)} {f : K →+* K} {q : ℕ}

def frob (σ : Equiv.Perm (Fin n)) (f : K →+* K) : (Mat K n)ˣ →* (Mat K n)ˣ :=
  (Units.map (Matrix.reindexRingEquiv (PS K) σ).toMonoidHom).comp (ICv.mp (PowerSeries.map f))

structure Stable (S : Set (MvPolynomial (Bi n) ℤ)) (v : Fin n → ℤ)
    (σ : Equiv.Perm (Fin n)) (f : K →+* K) : Prop where
  fix : ∀ i, v (σ i) = v i
  stable : ∀ x, ICv.good S x → ICv.good S (frob σ f x)

set_option maxHeartbeats 3000000 in
lemma Stable.sym (h : Stable S v σ f) (i : Fin n) : v (σ.symm i) = v i :=
  (h.fix _).symm.trans (by rw [Equiv.apply_symm_apply])

set_option maxHeartbeats 3000000 in
lemma Stable.good (h : Stable S v σ f) (hx : Good S v x) : Good S v (frob σ f x) := by
  have aux (X : Mat K n) (hh : Safe v X) :
      Safe v (Matrix.of fun i j => PowerSeries.map f (X (σ.symm i) (σ.symm j))) := by
    intro i j r hr
    rw [Matrix.of_apply,PowerSeries.coeff_map,hh _ _ r (by simpa only [h.sym] using hr),map_zero]
  exact ⟨h.stable _ hx.1,aux _ hx.2.1,aux _ hx.2.2⟩

set_option maxHeartbeats 3000000 in
lemma frob_sub (σ : Equiv.Perm (Fin n)) (f : K →+* K) (x : (Mat K n)ˣ) (i j : Fin n) :
    ((frob σ f x).val-1) i j = PowerSeries.map f ((x.val-1) (σ.symm i) (σ.symm j)) := by
  rw [Matrix.sub_apply,Matrix.sub_apply,map_sub]
  congr 1
  · simp [Matrix.one_apply,apply_ite (PowerSeries.map f)]

set_option maxHeartbeats 3000000 in
lemma Stable.layer (h : Stable S v σ f) (hx : Layer S v a x) : Layer S v a (frob σ f x) := by
  refine ⟨h.good hx.1,?_⟩
  intro i j r hr
  rw [frob_sub,PowerSeries.coeff_map,hx.2 _ _ r (by simpa only [deg,h.sym] using hr),map_zero]

set_option maxHeartbeats 3000000 in
lemma Stable.lead (h : Stable S v σ f) (x : (Mat K n)ˣ) :
    lead v a (frob σ f x) = Descent.sem σ f (lead v a x) := by
  ext i j
  simp only [Descent.sem,CL.lead,piece,Matrix.of_apply,frob_sub,PowerSeries.coeff_map,deg,h.sym]
  split <;> simp

set_option maxHeartbeats 3000000 in
theorem lang_add [IsAlgClosed K] (f : K →+* K) (hq : 1 < q) (hf : ∀ z, f z = z ^ q)
    {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : V →+ V) (hF : ∀ (c : K) x, F (c • x) = f c • F x)
    (hi : Function.Injective F) (x : V) : ∃ y, y = x + F y := by
  have hh : ∀ (c : K) x, F (c • x) = c ^ q • F x := by
    intro c x
    rw [hF,hf]
  let e := AddEquiv.ofBijective F ⟨hi, GD.semi_surj q hq F hh hi⟩
  have hs : Submodule.span K {x | F x = x} = ⊤ := DGL.lang q hq e hh
  have h : x ∈ Submodule.span K {x | F x = x} := by rw [hs];trivial
  have aux : ∀ c : K, ∃ y, y = c • x + F y := by
    induction h using Submodule.span_induction with
    | mem x hx =>
      intro c
      obtain ⟨d,hd⟩ := lang_coeff f q hq hf c
      refine ⟨d • x,?_⟩
      rw [hF,show F x = x from hx,←add_smul,←hd]
    | zero => intro c;exact ⟨0,by simp⟩
    | add x y _ _ ihx ihy =>
      intro c
      obtain ⟨u,hu⟩ := ihx c
      obtain ⟨w,hw⟩ := ihy c
      refine ⟨u+w,?_⟩
      rw [map_add,smul_add,add_add_add_comm (c • x),←hu,←hw]
    | smul j x _ ih =>
      intro c
      rw [smul_smul]
      exact ih _
  simpa only [one_smul] using aux 1

set_option maxHeartbeats 3000000 in
theorem improve [IsAlgClosed K] (d : RingData K S v) (hs : Stable S v σ f)
    (hq : 1<q) (hf : ∀ z, f z = z^q) (ha : 0 < a) (hx : Layer S v a x) :
    ∃ y, Layer S v a y ∧ Layer S v (a+1) (y⁻¹*x*frob σ f y) := by
  let L := weights d ha
  have hmem (m : L) : Descent.sem σ f m.val ∈ L := by
    obtain ⟨b,hb,hb'⟩ := m.property
    exact ⟨_,hs.layer hb,by rw [hs.lead,hb']⟩
  let F : L →+ L :=
    { toFun := fun m => ⟨_,hmem m⟩
      map_zero' := Subtype.ext (by change Descent.sem σ f 0 = 0;ext;simp [Descent.sem])
      map_add' := fun _ _ => Subtype.ext (Descent.sem_add _ _ _ _) }
  have hF (c : K) (u : L) : F (c • u) = f c • F u :=
    Subtype.ext (Descent.sem_smul _ _ _ _)
  have hi : Function.Injective F := fun _ _ e =>
    Subtype.ext (Descent.sem_inj σ f (congrArg Subtype.val e))
  let m : L := ⟨lead v a x,x,hx,rfl⟩
  obtain ⟨z,hz⟩ := lang_add f hq hf F hF hi m
  obtain ⟨y,hy,hy'⟩ := z.property
  have e : lead v a y = lead v a x + lead v a (frob σ f y) := by
    rw [hs.lead,hy']
    exact congrArg Subtype.val hz
  have hr := ((hy.inv d).mul hx d).mul (hs.layer hy) d
  refine ⟨y,hy,hr.1,hr.2.next ?_⟩
  change lead v a (y⁻¹*x*frob σ f y) = 0
  rw [((hy.inv d).mul hx d).lead_mul (hs.layer hy) ha,(hy.inv d).lead_mul hx ha,add_assoc,
    ←e,←(hy.inv d).lead_mul hy ha,inv_mul_cancel,lead_one]

set_option maxHeartbeats 3000000 in
theorem approx [IsAlgClosed K] (d : RingData K S v) (hs : Stable S v σ f)
    (hq : 1<q) (hf : ∀ z, f z = z^q) (hx : Layer S v 1 x) :
    ∃ u : ℕ → (Mat K n)ˣ, ∀ m : ℕ, Good S v (u m) ∧
      High v (m+1) ((u (m+1)).val - (u m).val) ∧
      High v (m+1) ((u (m+1)).inv - (u m).inv) ∧
      High v (m+1) ((x * frob σ f (u m)).val - (u m).val) := by
  let Valid (m : ℕ) (y : (Mat K n)ˣ) :=
    Good S v y ∧ Layer S v (m+1) (y⁻¹ * x * frob σ f y)
  have start : Valid 0 1 := ⟨Good.one d,by simpa using hx⟩
  have step (m : ℕ) (y : {y // Valid m y}) :
      ∃ z : {z // Valid (m+1) z}, High v (m+1) (z.val.val - y.val.val) ∧
      High v (m+1) (z.val.inv - y.val.inv) := by
    obtain ⟨z,hz,hz'⟩ := improve d hs hq hf (by omega) y.property.2
    have h : Valid (m+1) (y.val*z) := by
      refine ⟨y.property.1.mul d hz.1,?_⟩
      simpa only [Nat.cast_add,Nat.cast_one,mul_inv_rev,map_mul,mul_assoc] using hz'
    refine ⟨⟨_,h⟩,?_,?_⟩
    · have hu := y.property.1.2.1.hi.mul hz.2
      rw [zero_add,mul_sub,mul_one] at hu
      exact hu
    · have hu := (hz.inv d).2.mul y.property.1.2.2.hi
      rw [add_zero,sub_mul,one_mul] at hu
      exact hu
  choose nxt hn using step
  let u : ∀ m : ℕ, {y // Valid m y} := Nat.rec ⟨1,start⟩ nxt
  refine ⟨fun m => (u m).val,fun m => ⟨(u m).property.1,(hn m (u m)).1,(hn m (u m)).2,?_⟩⟩
  have hu := (u m).property.1.2.1.hi.mul (u m).property.2.2
  rw [zero_add,mul_sub,←Units.val_mul,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,mul_one] at hu
  exact hu

open Filter
def red (K : Type) [Field K] (N : ℕ) :=
  Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PS K)^N})

set_option maxHeartbeats 3000000 in
lemma red_eq {N : ℕ} {A B : PS K} :
    red K N A = red K N B ↔ ∀ r, r < N → PowerSeries.coeff r A = PowerSeries.coeff r B := by
  simp only [red,Ideal.Quotient.eq,Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff,
    map_sub,sub_eq_zero]

set_option maxHeartbeats 3000000 in
lemma eq_red {A B : PS K} (h : ∀ N, red K N A = red K N B) : A = B :=
  PowerSeries.ext fun r => red_eq.mp (h (r+1)) r (by omega)

set_option maxHeartbeats 3000000 in
lemma matrix_eq {A B : Mat K n} (h : ∀ N,
    (red K N).mapMatrix A = (red K N).mapMatrix B) : A = B :=
  Matrix.ext fun i j => eq_red fun N => congrArg (fun Z => Z i j) (h N)

set_option maxHeartbeats 3000000 in
theorem High.red {V : ℕ → Mat K n} (hV : ∀ m : ℕ, High v (m+1) (V m))
    (N : ℕ) : ∀ᶠ m in atTop, (CL.red K N).mapMatrix (V m) = 0 := by
  have h (i j : Fin n) (r : Fin N) : ∀ᶠ m : ℕ in atTop,
      PowerSeries.coeff r.val (V m i j) = 0 := by
    filter_upwards [eventually_ge_atTop (deg v i j r.val).toNat] with m hm
    exact hV m i j _ (by omega)
  have h' := eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr (h i j)
  filter_upwards [h'] with m hm
  ext i j
  change CL.red K N (V m i j) = 0
  rw [←map_zero (CL.red K N),red_eq]
  intro r hr
  rw [map_zero]
  exact hm i j ⟨r,hr⟩

set_option maxHeartbeats 3000000 in
theorem limit (U : ℕ → Mat K n) (hU : ∀ m : ℕ, High v (m+1) (U (m+1) - U m))
    (hu : ∀ m, Safe v (U m)) :
    ∃ X : Mat K n, Safe v X ∧ ∀ N, ∀ᶠ m in atTop,
      (red K N).mapMatrix (U m) = (red K N).mapMatrix X := by
  let X : Mat K n := Matrix.of fun i j =>
    PowerSeries.mk fun r => PowerSeries.coeff r (U (deg v i j r).toNat i j)
  refine ⟨X,?_,?_⟩
  · intro i j r hr
    simp only [X,Matrix.of_apply,PowerSeries.coeff_mk]
    exact hu _ i j _ hr
  intro N
  have h (i j : Fin n) (r : Fin N) : ∀ᶠ m : ℕ in atTop,
      PowerSeries.coeff r.val (U m i j) = PowerSeries.coeff r.val (X i j) := by
    filter_upwards [eventually_ge_atTop (deg v i j r.val).toNat] with m hm
    induction m,hm using Nat.le_induction with
    | base => simp [X]
    | succ m hm ih =>
      have h := hU m i j r.val (by omega)
      rw [Matrix.sub_apply,map_sub,sub_eq_zero] at h
      exact h.trans ih
  have h' := eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr (h i j)
  filter_upwards [h'] with m hm
  exact Matrix.ext fun i j => red_eq.mpr fun r hr => hm i j ⟨r,hr⟩

set_option maxHeartbeats 3000000 in
lemma red_frob (σ : Equiv.Perm (Fin n)) (f : K →+* K) {N : ℕ}
    (h : (red K N).mapMatrix x.val = (red K N).mapMatrix y.val) :
    (red K N).mapMatrix (frob σ f x).val = (red K N).mapMatrix (frob σ f y).val := by
  ext i j
  change red K N (PowerSeries.map f (x.val (σ.symm i) (σ.symm j))) =
         red K N (PowerSeries.map f (y.val (σ.symm i) (σ.symm j)))
  have h' : red K N (x.val (σ.symm i) (σ.symm j)) = red K N (y.val (σ.symm i) (σ.symm j)) :=
    congrArg (fun A => A (σ.symm i) (σ.symm j)) h
  exact red_eq.mpr fun r hr => by
    rw [PowerSeries.coeff_map,PowerSeries.coeff_map,red_eq.mp h' r hr]

set_option maxHeartbeats 3000000 in
theorem positive [IsAlgClosed K] (d : RingData K S v) (hs : Stable S v σ f)
    (hq : 1<q) (hf : ∀ z, f z = z^q) (hx : Layer S v 1 x) :
    ∃ y, Good S v y ∧ x * frob σ f y = y := by
  obtain ⟨u,hu⟩ := approx d hs hq hf hx
  obtain ⟨A,hA,ha⟩ := limit (fun m => (u m).val) (fun m => (hu m).2.1)
    (fun m => (hu m).1.2.1)
  obtain ⟨B,hB,hb⟩ := limit (fun m => (u m).inv) (fun m => (hu m).2.2.1)
    (fun m => (hu m).1.2.2)
  have hab : A*B=1 := by
    apply matrix_eq
    intro N
    obtain ⟨m,e,e'⟩ := ((ha N).and (hb N)).exists
    rw [map_mul,←e,←e',←map_mul,(u m).val_inv]
  have hba : B*A=1 := by
    apply matrix_eq
    intro N
    obtain ⟨m,e,e'⟩ := ((ha N).and (hb N)).exists
    rw [map_mul,←e',←e,←map_mul,(u m).inv_val]
  let y : (Mat K n)ˣ := ⟨A,B,hab,hba⟩
  refine ⟨y,⟨?_,hA,hB⟩,?_⟩
  · intro p hp
    apply eq_red
    intro N
    obtain ⟨m,e⟩ := (ha N).exists
    have he : ICv.mp (red K N) (u m) = ICv.mp (red K N) y := Units.ext e
    rw [ICv.evmap,←he,←ICv.evmap,(hu m).1.1 p hp]
  · apply Units.ext
    apply matrix_eq
    intro N
    obtain ⟨m,e,e'⟩ := ((ha N).and (High.red (fun m => (hu m).2.2.2) N)).exists
    change (red K N).mapMatrix (u m).val = (red K N).mapMatrix y.val at e
    rw [map_sub,sub_eq_zero,Units.val_mul,map_mul] at e'
    rw [Units.val_mul,map_mul,←red_frob σ f e,e',e]

variable {G : Subgroup (M K n)ˣ}

def clift : (M K n)ˣ →* (Mat K n)ˣ :=
  ICv.mp (PowerSeries.C (R:=K))
set_option maxHeartbeats 3000000 in
lemma clift_good {z : (M K n)ˣ} (hz : ICv.good S z) : ICv.good S (clift z) := by
  have h := ICv.go (I:=Fin n) (R:=K) (T:=PowerSeries K) (S:=S) (x:=z) PowerSeries.C hz
  exact h

set_option maxHeartbeats 3000000 in
lemma c_safe {A : M K n} (h : block v A) : Safe v (PowerSeries.C.mapMatrix A) := by
  intro i j r hr
  change PowerSeries.coeff r (PowerSeries.C (A i j)) = 0
  rw [h _ _ (by omega),map_zero,map_zero]

set_option maxHeartbeats 3000000 in
lemma c_good [IsAlgClosed K] (hS : ∀ x, x ∈ G ↔ ICv.good S x)
    {Z : (M K n)ˣ} (hz : Z ∈ G) (hb : block v Z.val) :
    Good (K := K) S v (clift Z) := by
  refine ⟨clift_good ((hS _).mp hz),c_safe hb,?_⟩
  have h : block v Z.inv := by
    rw [←Matrix.inv_eq_right_inv Z.val_inv]
    exact ((levi_group (group G) v).group Z.val ⟨mats_mem hz,hb⟩).2.1.2
  exact c_safe h

set_option maxHeartbeats 3000000 in
theorem toLevi [IsAlgClosed K] (hS : ∀ x, x ∈ G ↔ ICv.good S x) (hcl : WG.closed (mats G))
    (hv : co (mats G) v) (hx : Good S v x) :
    ∃ Z ∈ G, block v Z.val ∧ High v 1 (x.val - (clift Z).val) := by
  let X := ICv.mp PowerSeries.constantCoeff x
  have hg : X ∈ G := (hS _).mpr (ICv.go _ hx.1)
  have hh : WN.High (-v) 0 X.val := by
    intro i j h
    simp only [Pi.neg_apply] at h
    change PowerSeries.constantCoeff (x.val i j) = 0
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hx.2.1 i j 0 (by omega)
  have hz := ray_limit (group G) hcl ((group G).co_neg hv) (mats_mem hg) hh
  obtain ⟨Z,hZ,he⟩ := hz
  have hb : block v Z.val := by
    intro i j hn
    rw [he]
    dsimp [WC.ray]
    rcases lt_or_gt_of_ne hn with ha|ha
    · rw [zero_pow (by omega : (-v i - -v j).toNat ≠ 0),mul_zero]
    rw [hh i j (by simp only [Pi.neg_apply];omega),zero_mul]
  refine ⟨Z,hZ,hb,?_⟩
  intro i j r h
  unfold deg at h
  rw [Matrix.sub_apply,map_sub,sub_eq_zero]
  change _ = PowerSeries.coeff r (PowerSeries.C (Z.val i j))
  by_cases hh' : v i = v j
  · have er : r = 0 := by omega
    rw [er,PowerSeries.coeff_zero_C,he]
    simp only [WC.ray,Matrix.of_apply,Pi.neg_apply,hh',sub_self,Int.toNat_zero,pow_zero,mul_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rfl
  rw [hb i j hh',map_zero,map_zero]
  exact hx.2.1 i j r (by omega)

set_option maxHeartbeats 3000000 in
lemma frob_c (σ : Equiv.Perm (Fin n)) (f : K →+* K) (Z : (M K n)ˣ) :
    frob σ f (clift Z) = clift (twistMap σ f Z) := by
  apply Units.ext
  apply Matrix.ext; intro i j
  exact PowerSeries.map_C f (Z.val (σ.symm i) (σ.symm j))

set_option maxHeartbeats 3000000 in
theorem solve [IsAlgClosed K] (d : RingData K S v) (hs : Stable S v σ f)
    (hq : 1<q) (hf : ∀ z, f z = z^q) (hS : ∀ x, x ∈ G ↔ ICv.good S x)
    (hcl : WG.closed (mats G)) (hv : co (mats G) v)
    (hlevi : ∀ X∈G, block v X.val → ∃ Y∈G, block v Y.val ∧ X * twistMap σ f Y = Y)
    (hx : Good S v x) : ∃ y, Good S v y ∧ x * frob σ f y = y := by
  obtain ⟨Z,hZ,hZb,hZ'⟩ := toLevi hS hcl hv hx
  obtain ⟨Y,hY,hYb,hY'⟩ := hlevi Z hZ hZb
  let y := clift Y
  have hy : Good S v y := c_good hS hY hYb
  have hfy := hs.good hy
  have he : clift Z * frob σ f y = y := by
    dsimp [y]
    rw [frob_c,←map_mul,hY']
  have hr : Layer S v 1 (y⁻¹*x*frob σ f y) := by
    refine ⟨((hy.inv d).mul d hx).mul d hfy,?_⟩
    have hu := (hy.2.2.hi.mul hZ').mul hfy.2.1.hi
    rw [zero_add,add_zero,mul_sub,sub_mul,mul_assoc y.inv (clift Z).val,
      ←Units.val_mul,he,y.inv_val] at hu
    exact hu
  obtain ⟨u,hu,he'⟩ := positive d hs hq hf hr
  refine ⟨y*u,hy.mul d hu,?_⟩
  have hh := congrArg (fun w => y*w) he'
  simp only [←mul_assoc,mul_inv_cancel,one_mul] at hh
  rw [map_mul,←mul_assoc,hh]

variable {W : PowerSeries K →+* E} {t : E} {g : E →+* E}

set_option maxHeartbeats 3000000 in
lemma ringData (hS : ∀ x, x ∈ G ↔ ICv.good S x) (hv : co (mats G) v)
    (hi : Function.Injective W) {Q : Subgroup (M E n)ˣ}
    (hQ : ∀ x, x ∈ Q ↔ ICv.good S x) : RingData K S v := by
  have h (x : (Mat K n)ˣ) : ICv.mp W x ∈ Q ↔ ICv.good S x := (hQ _).trans (reflect_good W hi x)
  refine ⟨(h _).mp (by rw [map_one];exact Q.one_mem),?_,?_,?_⟩
  · intro x y hx hy
    rw [←h,map_mul]
    exact Q.mul_mem ((h _).mpr hx) ((h _).mpr hy)
  · intro x hx
    rw [←h,map_inv]
    exact Q.inv_mem ((h _).mpr hx)
  · intro c
    obtain ⟨z,hz,he⟩ := hv c
    refine ⟨clift z,clift_good ((hS _).mp hz),?_,?_⟩
    · change PowerSeries.C.mapMatrix z.val = _
      rw [he]
      apply Matrix.ext; intro i j
      change PowerSeries.C (pt v c i j) = _
      simp [pt,Matrix.diagonal_apply,apply_ite PowerSeries.C]
    · change PowerSeries.C.mapMatrix z.inv = _
      rw [←Matrix.inv_eq_right_inv z.val_inv,he,WN.pt_inv]
      apply Matrix.ext; intro i j
      change PowerSeries.C (pt v c⁻¹ i j) = _
      simp [pt,Matrix.diagonal_apply,apply_ite PowerSeries.C,zpow_neg]

set_option maxHeartbeats 3000000 in
lemma comm_frob (σ : Equiv.Perm (Fin n)) (hwg : ∀ z, g (W z) = W (PowerSeries.map f z))
    (x : (Mat K n)ˣ) : ICv.mp W (frob σ f x) = twistMap σ g (ICv.mp W x) := by
  apply Units.ext
  apply Matrix.ext; intro i j
  exact (hwg (x.val (σ.symm i) (σ.symm j))).symm

set_option maxHeartbeats 3000000 in
lemma entry_safe (hi : Function.Injective W) (ht : W PowerSeries.X = t)
    (z : PowerSeries K) (a b : ℤ) :
    t ^ (-a) * W z * t ^ b ∈ W.range ↔
      ∀ r : ℕ, (r:ℤ) < a-b → PowerSeries.coeff r z = 0 := by
  have hn : t ≠ 0 := by
    rw [←ht]
    rw [←map_zero W]
    exact hi.ne PowerSeries.X_ne_zero
  rw [mul_right_comm,←zpow_add₀ hn,show -a+b=-(a-b) by ring]
  by_cases h : 0 ≤ a-b
  · have hd : ∀ r : ℕ, (r:ℤ) < a-b ↔ r < (a-b).toNat := fun r => by omega
    simp only [hd,←PowerSeries.X_pow_dvd_iff,zpow_neg]
    rw [←show t^((a-b).toNat) = t^(a-b) by rw [←zpow_natCast,Int.toNat_of_nonneg h]]
    have hu : t ^ (a-b).toNat ≠ 0 := pow_ne_zero _ hn
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨y,hi ?_⟩
      rw [map_mul,map_pow,ht,hy,mul_inv_cancel_left₀ hu]
    · rintro ⟨y,rfl⟩
      exact ⟨y,by rw [map_mul,map_pow,ht,inv_mul_cancel_left₀ hu]⟩
  · refine iff_of_true ?_ (fun r hr => by omega)
    have he : 0 ≤ -(a-b) := by omega
    rw [←Int.toNat_of_nonneg he,zpow_natCast]
    exact W.range.mul_mem (W.range.pow_mem (show t∈W.range from ⟨_,ht⟩) _) ⟨_,rfl⟩

set_option maxHeartbeats 3000000 in
lemma diagInv (hi : Function.Injective W) (ht : W PowerSeries.X = t)
    {d : (M E n)ˣ} (hd : d.val = Matrix.diagonal (fun i => t ^ v i)) :
    d.inv = Matrix.diagonal (fun i => t ^ (-v i)) := by
  have hn : t ≠ 0 := by
    rw [←ht]
    rw [←map_zero W]
    exact hi.ne PowerSeries.X_ne_zero
  rw [←Matrix.inv_eq_right_inv d.val_inv]
  apply Matrix.inv_eq_right_inv
  rw [hd,Matrix.diagonal_mul_diagonal]
  apply Matrix.ext; intro i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,←zpow_add₀ hn,add_neg_cancel,zpow_zero]
  rw [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

set_option maxHeartbeats 3000000 in
lemma conjugate_integral (hi : Function.Injective W) (ht : W PowerSeries.X = t)
    {d : (M E n)ˣ} (hd : d.val = Matrix.diagonal (fun i => t ^ v i)) :
    (∀ i, ICv.coord (d⁻¹ * ICv.mp W x * d) i ∈ W.range) ↔ Safe v x.val ∧ Safe v x.inv := by
  have e (X : Mat K n) : (∀ i j, (d.inv * W.mapMatrix X * d.val) i j ∈ W.range) ↔
      Safe v X := by
    rw [diagInv hi ht hd,hd]
    unfold Safe
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
    exact forall_congr' fun i => forall_congr' fun j => entry_safe hi ht _ _ _
  rw [←e,←e]
  constructor
  · intro h
    refine ⟨fun i j => h (true,i,j),?_⟩
    intro i j
    rw [mul_assoc]
    exact h (false,i,j)
  · rintro ⟨hp,hm⟩ ⟨b,i,j⟩
    cases b
    · have hm := hm i j
      rw [mul_assoc] at hm
      exact hm
    · exact hp i j

set_option maxHeartbeats 3000000 in
lemma lift_integral (hi : Function.Injective W) {z : (M E n)ˣ}
    (h : ∀ i, ICv.coord z i ∈ W.range) : ∃ y : (Mat K n)ˣ, ICv.mp W y = z := by
  have hv (i j) : ∃ u, W u = z.val i j := h (true,i,j)
  have hn (i j) : ∃ u, W u = z.inv i j := h (false,i,j)
  choose a ea using hv
  choose b eb using hn
  let A : Mat K n := Matrix.of a
  let B : Mat K n := Matrix.of b
  let r : Mat K n →+* M E n := W.mapMatrix
  have er : Function.Injective r := fun _ _ h =>
    Matrix.ext fun i j => hi (congrArg (fun m : M E n => m i j) h)
  have hA : r A = z.val := Matrix.ext ea
  have hB : r B = z.inv := Matrix.ext eb
  have ab : A * B = 1 := er (by rw [map_mul,hA,hB,z.val_inv,map_one])
  have ba : B * A = 1 := er (by rw [map_mul,hB,hA,z.inv_val,map_one])
  exact ⟨⟨A,B,ab,ba⟩,Units.ext hA⟩

set_option maxHeartbeats 3000000 in
lemma integral_image (W : PowerSeries K →+* E) (x : (Mat K n)ˣ) :
    ∀ i, ICv.coord (ICv.mp W x) i ∈ W.range := by
  rintro ⟨b,i,j⟩
  cases b
  · exact ⟨x.inv i j,rfl⟩
  · exact ⟨x.val i j,rfl⟩
end
end SatakeData.Reverse.CL

namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WY LiuWeyl.WN
variable {K E : Type} [Field K] [Field E] {n : ℕ} {S : Set (MvPolynomial (Bi n) ℤ)}


set_option maxHeartbeats 3000000 in
theorem cartan_lang [IsAlgClosed K] (G : Subgroup (M K n)ˣ)
    (hS : ∀ x, x∈G ↔ ICv.good S x) (hcl : WG.closed (mats G))
    (v : Fin n → ℤ) (hv : co (mats G) v)
    (σ : Equiv.Perm (Fin n)) (hs : ∀ i, v (σ i) = v i)
    (f : K →+* K) {q : ℕ} (hq : 1 < q) (hf : ∀ x, f x = x^q)
    (hst : ∀ x∈G, twistMap σ f x ∈ G)
    (W : PowerSeries K →+* E) (hi : Function.Injective W)
    (g : E →+* E) (hwg : ∀ z, g (W z) = W (PowerSeries.map f z))
    (hse : ∀ x : (M E n)ˣ, ICv.good S x → ICv.good S (twistMap σ g x))
    (t : E) (ht : W PowerSeries.X = t)
    (d : (M E n)ˣ) (hd : d.val = Matrix.diagonal (fun i => t ^ v i)) (hdG : ICv.good S d)
    {x : (M E n)ˣ} (hx : CartanInt S W x) (hx' : CartanInt S W (d⁻¹ * x * d))
    (hlevi : ∀ X∈G, WG.block v X.val → ∃ Y∈G, WG.block v Y.val ∧ X * twistMap σ f Y = Y) :
    ∃ y, CartanInt S W y ∧ CartanInt S W (d⁻¹*y*d) ∧ x * twistMap σ g y = y := by
  letI : Algebra K E := (W.comp PowerSeries.C).toAlgebra
  obtain ⟨Q,hQ⟩ := ICv.groupE (W.comp PowerSeries.C) S G hS
  have r := CL.ringData hS hv hi hQ
  have b : CL.Stable S v σ f := by
    refine ⟨hs,fun z hz => (reflect_good W hi _).mp ?_⟩
    rw [CL.comm_frob σ hwg]
    exact hse _ (ICv.go _ hz)
  obtain ⟨X,hX⟩ := CL.lift_integral hi hx.2
  subst x
  have he := (CL.conjugate_integral hi ht hd).mp hx'.2
  have hu : CL.Good S v X := ⟨(reflect_good W hi _).mp hx.1,he⟩
  obtain ⟨Y,hY,hY'⟩ := CL.solve r b hq hf hS hcl hv hlevi hu
  have hYg := ICv.go W hY.1
  have hdQ := (hQ d).mpr hdG
  have hyQ := (hQ _).mpr hYg
  refine ⟨ICv.mp W Y,⟨hYg,CL.integral_image _ _⟩,⟨(hQ _).mp
    (Q.mul_mem (Q.mul_mem (Q.inv_mem hdQ) hyQ) hdQ),
    (CL.conjugate_integral hi ht hd).mpr hY.2⟩,?_⟩
  rw [←CL.comm_frob σ hwg,←map_mul,hY']
end SatakeData.Reverse

namespace InnerFlag
noncomputable section
open SatakeData SatakeData.Reverse SatakeCount LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WN
variable {K B E k : Type} [Field K] [Field B] [Field E] [Field k] {n r : ℕ}
  {G : Subgroup (M B n)ˣ} {w u : Fin n → Lattice r} {L : Subgroup (M k n)ˣ}
  {D : Finset (Lattice r × Lattice r)} {h : Lattice r} {τ : Equiv.Perm (Fin n)}
  {S : Set (MvPolynomial (Bi n) ℤ)} {G₀ : Subgroup (M K n)ˣ}

set_option maxHeartbeats 3000000 in
lemma irred_ks [IsAlgClosed K] (α : K →+* B) (hS : ∀ x, x ∈ G ↔ ICv.good S x)
    (hk : ∀ x, x ∈ G₀ ↔ ICv.good S x) (hirr : irred (mats G)) : irred (mats G₀) := by
  let _ := α.toAlgebra
  have iso (f : WG.P K n) : WG.zero (mats G₀) f ↔
      WG.zero (mats G) (MvPolynomial.map α f) := by
    constructor
    · rintro hz _ ⟨x,hx,rfl⟩
      rw [MvPolynomial.eval_map]
      exact good_point hk ((hS _).mp hx) f hz
    · rintro hz _ ⟨x,hx,rfl⟩
      have hh := hz _ (mats_mem ((hS _).mpr (ICv.go α ((hk _).mp hx))))
      apply α.injective
      rw [MvPolynomial.eval₂_comp,map_zero]
      rw [MvPolynomial.eval_map] at hh
      exact hh
  intro f g h
  rw [iso,map_mul] at h
  exact (hirr _ _ h).imp (iso _).mpr (iso _).mpr

set_option maxHeartbeats 3000000 in
lemma cFrob (P : PlaceData K E n)
    (hk : ∀ x, x ∈ G₀ ↔ ICv.good P.S x)
    :
    ∀ x ∈ G₀, twistMap P.σ P.f x ∈ G₀ := by
  intro x hx
  have hy := (P.good _).mp (P.stable _ ((P.good _).mpr (ICv.go P.ρ ((hk _).mp hx))))
  have he : twistMap P.σ P.g (ICv.mp P.ρ x) = ICv.mp P.ρ (twistMap P.σ P.f x) := by
    apply Units.ext
    ext i j
    exact P.const _
  rw [he] at hy
  exact (hk _).mpr ((reflect_good P.ρ P.ρ.injective _).mp hy)


set_option maxHeartbeats 3000000 in
theorem geom_cartan [IsAlgClosed K] [IsAlgClosed B] [IsAlgClosed k] (P : PlaceData K E n)
    (p m : ℕ) [ExpChar K p] (hq : 1 < p ^ m) (hfq : ∀ x, P.f x = x ^ (p ^ m))
    (α : K →+* B) (j : B →+* E)
    (W : PowerSeries K →+* E) (hi : Function.Injective W)
    (hW : ∀ z, W (PowerSeries.C z) = P.ρ z)
    (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z))
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (hAO : P.A ⊓ P.O = W.range)
    (O : ValuationSubring E) (ho : P.O = O.toSubring)
    (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (hS : ∀ x, x ∈ G ↔ ICv.good P.S x)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (P.σ i) (P.σ j) = x.val i j)
    (hp : ∀ i j, pairing (w (P.σ i)) (u (τ j)) = pairing (w i) (u j))
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w P.σ h)
    (t : P.Fˣ) (ht : W PowerSeries.X = t.val.val) (ht' : t.inv.val ∉ P.O) :
    ∀ b : P.H, ∃ i : Index w P.σ, b ∈ DoubleCoset.doubleCoset
      (P.torEl (P.diagonals hG hS j) t i) P.C P.C := by
  intro x
  obtain ⟨hx,hxa,hxf⟩ := (P.local_mem _).mp x.property
  have hg := geom_gauss P α j W hi hW hA O ho hAO hG hS hr hx hxa
  obtain ⟨a,g,l,ha,hg,hl,he⟩ :=
    geom_dom P α j hW hA hG hS hL h (upUnit P.F t) ht hg
  have htinv : (upUnit P.F t).val⁻¹ ∉ P.O := by
    change ((t⁻¹).val.val) ∉ P.O at ht'
    rw [Units.val_inv_eq_inv_val,Subfield.coe_inv] at ht'
    exact ht'
  obtain ⟨ha',hd⟩ := cartan_stable P α W hi hwg hA hAO O ho hG hL hS hs hp hr hf
    (upUnit P.F t) ht htinv hxf ha hg hl he
  let d := element P.F w a t
  let G₀ := G.comap (ICv.mp α)
  have hk (z) : z ∈ G₀ ↔ ICv.good P.S z :=
    (hS _).trans (reflect_good α α.injective z)
  have hirr := irred_ks α hS hk hG.irreducible
  have hw := co_ks α hS hk hG a
  have hst := cFrob P hk
  have hh := levi_lang hirr (closed_of_good hk) hk hw ha' P.f p m hq hfq hst
  have hdval : d.val = Matrix.diagonal (fun i => t.val.val ^ grade w a i) := by
    change Matrix.diagonal (fun i => (upUnit P.F t ^ grade w a i).val) = _
    simp only [element_exp,element_pow]
  have hdg : ICv.good P.S d := hG.diagUnit_good _ hS j a _
  obtain ⟨d',hd',hx'⟩ := geom_fix P W hAO hwg x hg hl he hd
    (fun z hz hz' => cartan_lang G₀ hk (closed_of_good hk) (grade w a) hw P.σ ha'
      P.f hq hfq hst W hi P.g hwg
      (fun b hb => (P.good _).mp (P.stable _ ((P.good _).mpr hb)))
      t.val.val ht d hdval hdg hz hz' hh)
  let i : Index w P.σ := ⟨a,ha'⟩
  have he' : d' = P.torEl (P.diagonals hG hS j) t i := Subtype.ext hd'
  exact ⟨i,he' ▸ hx'⟩
end
end InnerFlag

noncomputable section
namespace Spherical
open SatakeData SatakeData.Reverse LiuWeyl LiuWeyl.WY DoubleCoset SatakeCount
variable {K E : Type} [Field K] [Field E] {n : ℕ}
set_option maxHeartbeats 3000000 in
private lemma reps_of_code {H T : Type} [Group H] [Finite T] (C : Subgroup H) (b : H)
    (f : C → T)
    (hf : ∀ x y : C, f x = f y → (x.val*b)⁻¹ * (y.val*b) ∈ C) :
    ∃ R, RepData C b R := by
  classical
  let p : C → H ⧸ C := fun x => QuotientGroup.mk (x.val*b)
  let Q := Set.range p
  choose s hs using (fun q : ↥Q => show ∃ x, p x = q.val from q.property)
  have hi : Function.Injective (fun q : ↥Q => f (s q)) := by
    intro i j h
    apply Subtype.ext
    rw [←hs i,←hs j]
    exact QuotientGroup.eq.mpr (hf _ _ h)
  letI : Finite ↥Q := Finite.of_injective _ hi
  letI : Fintype ↥Q := Fintype.ofFinite _
  let a : ↥Q → H := fun q => (s q).val * b
  let R := Finset.univ.image a
  refine ⟨R,?_,?_⟩
  · intro y hy
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hy
    exact mem_doubleCoset.mpr ⟨_, (s q).property,1,C.one_mem,(mul_one _).symm⟩
  intro y hy
  obtain ⟨x,hx,z,hz,rfl⟩ := mem_doubleCoset.mp hy
  let q : ↥Q := ⟨p ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩⟩
  have hq : QuotientGroup.mk (x*b*z) = q.val := by
    symm
    apply QuotientGroup.eq.mpr
    change (x*b)⁻¹ * (x*b*z) ∈ C
    rwa [inv_mul_cancel_left]
  refine ⟨⟨a q,Finset.mem_image_of_mem a (Finset.mem_univ _)⟩,?_,?_⟩
  · exact QuotientGroup.eq.mp ((hs q).trans hq.symm)
  rintro ⟨y,hy⟩ h
  obtain ⟨q',_,rfl⟩ := Finset.mem_image.mp hy
  have hh : q' = q := Subtype.ext ((hs q').symm.trans ((QuotientGroup.eq.mpr h).trans hq))
  exact Subtype.ext (congrArg a hh)

set_option maxHeartbeats 3000000 in
private lemma bound_series (W : PowerSeries K →+* E)
    (hi : Function.Injective W) (x : M E n)
    (hx : ∀ i j, x i j ∈ Subfield.closure (Set.range W)) :
    ∃ m : ℕ, ∀ i j, (W PowerSeries.X)^m * x i j ∈ W.range := by
  choose d hd using fun i j => clear_series W hi (x i j) (hx i j)
  let m := ∑ i, ∑ j, d i j
  refine ⟨m,?_⟩
  intro i j
  have hle : d i j ≤ m := le_trans
    (Finset.single_le_sum (f:=d i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    (Finset.single_le_sum (f:=fun a => ∑ b, d a b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
  have he := W.range.mul_mem
    (W.range.pow_mem (show W PowerSeries.X ∈ W.range from ⟨_,rfl⟩) (m-d i j)) (hd i j)
  rwa [←mul_assoc,←pow_add,Nat.sub_add_cancel hle] at he

set_option maxHeartbeats 3000000 in
private lemma integral_close (R : Subring E) (t : E) (d m : ℕ)
    (x y b : (M E n)ˣ)
    (hx : ∀ i j, x.inv i j ∈ R)
    (h1 : ∀ i j, t^d * b.inv i j ∈ R) (h2 : ∀ i j, t^m * b.val i j ∈ R)
    (he : ∀ i j, ∃ z ∈ R, y.val i j - x.val i j = t^(d+m)*z) :
    ∀ i j, ((x*b)⁻¹ * (y*b)).val i j ∈ R := by
  choose z hz he' using he
  let Z : M E n := Matrix.of z
  have hy : y.val = x.val + t^(d+m) • Z := by
    ext i j
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact (sub_eq_iff_eq_add'.mp (he' i j))
  have hi : ∀ i j, ((t^d • b.inv) * x.inv * Z * (t^m • b.val)) i j ∈ R :=
    mat_mul_mem R (mat_mul_mem R (mat_mul_mem R h1 hx) hz) h2
  have eq : ((x*b)⁻¹ * (y*b)).val = 1 + (t^d • b.inv) * x.inv * Z * (t^m • b.val) := by
    change b.inv * x.inv * (y.val * b.val) = _
    rw [hy,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc b.inv,←Matrix.mul_assoc x.inv,
      x.inv_val,Matrix.one_mul,b.inv_val]
    rw [pow_add,mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_assoc b.inv x.inv Z,Matrix.mul_assoc b.inv]
    simp only [Matrix.mul_assoc]
    rw [smul_comm (t^d) (t^m)]
  intro i j
  rw [eq,Matrix.add_apply]
  exact R.add_mem (mat_one_mem R i j) (hi i j)

set_option maxHeartbeats 3000000 in
private lemma finite_coeffs (P : PlaceData K E n) {q : ℕ} (hq : 1 < q)
    (hf : ∀ z, P.f z = z^q)
    (W : PowerSeries K →+* E) (hi : Function.Injective W)
    (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z))
    (hO : P.A ⊓ P.O = W.range) (N : ℕ) :
    ∃ (T : Type) (_ : Finite T) (f : P.C → T), ∀ x y : P.C, f x = f y →
      ∀ i j, ∃ z ∈ W.range,
        y.val.val.val i j - x.val.val.val i j = (W PowerSeries.X)^N * z := by
  choose a ha hg using fun x : P.C => lift_compact P W hi hO x.property
  let c (x : P.C) (l : ℕ) (i j : Fin n) := PowerSeries.coeff l ((a x).val i j)
  have shift (x : P.C) (l : ℕ) (i j : Fin n) :
      c x l (P.σ i) (P.σ j) = (c x l i j)^q := by
    have he : (a x).val (P.σ i) (P.σ j) = PowerSeries.map P.f ((a x).val i j) := by
      apply hi
      rw [←hwg]
      change (ICv.mp W (a x)).val (P.σ i) (P.σ j) = P.g ((ICv.mp W (a x)).val i j)
      have hfix := ((P.local_mem _).mp x.val.property).2.2
      have hh := congrArg (fun b : (M E n)ˣ => b.val (P.σ i) (P.σ j)) hfix
      change (twistMap P.σ P.g x.val.val).val (P.σ i) (P.σ j) = _ at hh
      rw [twist_entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hh
      rw [ha]
      exact hh.symm
    unfold c
    rw [he,PowerSeries.coeff_map,hf]
  have iterate (x : P.C) (l : ℕ) (i j : Fin n) (m : ℕ) :
      c x l ((P.σ ^ m) i) ((P.σ ^ m) j) = (c x l i j)^(q^m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' P.σ,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
        shift,ih,pow_succ q,pow_mul]
  let d := q ^ orderOf P.σ
  have hd : 1 < d := Nat.one_lt_pow (orderOf_pos P.σ).ne' hq
  let U := {z : K | z^d = z}
  have hu : U.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot
      (Polynomial.X_pow_sub_X_ne_zero (R:=K) hd)).subset ?_
    intro z hz
    change Polynomial.eval z (Polynomial.X ^ d - Polynomial.X) = 0
    rw [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X]
    exact sub_eq_zero.mpr hz
  letI : Finite ↥U := hu
  have hmem (x : P.C) (l : Fin N) (i j : Fin n) : c x l i j ∈ U := by
    have h := iterate x l i j (orderOf P.σ)
    rw [pow_orderOf_eq_one] at h
    exact h.symm
  let f : P.C → Fin N → Fin n → Fin n → ↥U :=
    fun x l i j => ⟨_,hmem x l i j⟩
  refine ⟨_,inferInstance,f,?_⟩
  intro x y he i j
  have hdvd : PowerSeries.X ^ N ∣ ((a y).val i j - (a x).val i j) := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro l hl
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun (u : Fin N → Fin n → Fin n → ↥U) => (u ⟨l,hl⟩ i j).val) he.symm
  obtain ⟨z,hz⟩ := hdvd
  refine ⟨W z,⟨z,rfl⟩,?_⟩
  have e := congrArg W hz
  rw [map_sub,map_mul,map_pow] at e
  rw [←ha y,←ha x]
  exact e

set_option maxHeartbeats 3000000 in
theorem local_reps (P : PlaceData K E n) {q : ℕ} (hq : 1 < q)
    (hf : ∀ z, P.f z = z^q)
    (W : PowerSeries K →+* E) (hi : Function.Injective W)
    (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z))
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (hO : P.A ⊓ P.O = W.range) (b : P.H) :
    ∃ R, RepData P.C b R := by
  have hx := ((P.local_mem _).mp b.property).2.1
  have hy := ((P.local_mem _).mp (P.H.inv_mem b.property)).2.1
  rw [hA] at hx hy
  obtain ⟨d,hd⟩ := bound_series W hi b.val.inv hy
  obtain ⟨m,hm⟩ := bound_series W hi b.val.val hx
  obtain ⟨T,fin,f,hf'⟩ := finite_coeffs P hq hf W hi hwg hO (d+m)
  have right (x y : P.C) (he : f x = f y) (i j) :
      ((x.val*b)⁻¹*(y.val*b)).val.val i j ∈ P.O := by
    have hxi (r s) : x.val.val.inv r s ∈ W.range := by
      rw [←hO]
      exact ⟨((P.local_mem _).mp (P.H.inv_mem x.val.property)).2.1 r s,
        ((P.compact_mem _).mp x.property r s).2⟩
    have hh := integral_close W.range (W PowerSeries.X) d m
      x.val.val y.val.val b.val hxi hd hm (hf' x y he) i j
    rw [←hO] at hh
    exact hh.2
  apply reps_of_code P.C b f
  intro x y h
  apply (P.compact_mem _).mpr
  intro i j
  refine ⟨right x y h i j,?_⟩
  change (((x.val*b)⁻¹*(y.val*b))⁻¹).val.val i j ∈ P.O
  rw [mul_inv_rev,inv_inv]
  exact right y x h.symm i j

end Spherical
end
namespace InnerFlag

set_option maxHeartbeats 3000000 in
lemma is_unif {K E : Type} [Field K] [Field E] {F : Subfield E}
    (O : ValuationSubring E) (W : PowerSeries K →+* E) (hi : Function.Injective W)
    (hAO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (hf : F ≤ Subfield.closure (Set.range W)) (ht : W PowerSeries.X ∈ F) :
    W PowerSeries.X ≠ 0 ∧ ∀ x ∈ F,
      (x ∈ O ∧ (x = 0 ∨ x⁻¹ ∉ O)) ↔ ∃ y ∈ F, y ∈ O ∧ x = W PowerSeries.X*y := by
  have hn : W PowerSeries.X ≠ 0 := by
    rw [←map_zero W]
    exact hi.ne PowerSeries.X_ne_zero
  have int (a : PowerSeries K) : W a ∈ O := by
    have h : W a ∈ W.range := ⟨a,rfl⟩
    rw [←hAO] at h
    exact h.2
  have lift {x : E} (hx : x ∈ F) (ho : x ∈ O) : ∃ a, W a = x := by
    change x ∈ W.range
    rw [←hAO]
    exact ⟨hf hx,ho⟩
  refine ⟨hn,fun x hx => ?_⟩
  constructor
  · rintro ⟨ho,hm⟩
    obtain ⟨a,rfl⟩ := lift hx ho
    have hdiv : PowerSeries.X ∣ a := by
      rw [PowerSeries.X_dvd_iff]
      by_contra hc
      have hu : IsUnit a := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc)
      obtain ⟨u,rfl⟩ := hu
      have hnu : W u.val ≠ 0 := (u.isUnit.map W).ne_zero
      apply hm.resolve_left hnu
      have he : (W u.val)⁻¹ = W u.inv := by
        apply inv_eq_of_mul_eq_one_right
        rw [←map_mul,u.val_inv,map_one]
      rw [he]
      exact int _
    obtain ⟨b,rfl⟩ := hdiv
    rw [map_mul] at hx
    refine ⟨W b,?_,int _,map_mul W _ _⟩
    simpa only [inv_mul_cancel_left₀ hn] using F.mul_mem (F.inv_mem ht) hx
  · rintro ⟨y,hy,ho,rfl⟩
    refine ⟨mul_mem (int PowerSeries.X) ho,or_iff_not_imp_left.mpr ?_⟩
    intro hn' hinv
    obtain ⟨b,hb⟩ := lift hy ho
    obtain ⟨c,hc⟩ := lift (F.inv_mem hx) hinv
    have he : PowerSeries.X*b*c = 1 := by
      apply hi
      rw [map_mul,map_mul,hb,hc,mul_inv_cancel₀ hn',map_one]
    have h := congrArg PowerSeries.constantCoeff he
    simp at h
end InnerFlag
