-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 145e4cd674e80bbcb0ff0e3dbf7603b18e4a2a1e.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.Stage1
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.Stage2





namespace PinPair
noncomputable section
open Orbit4 PinnedJet PinBundle PinRigidity
open FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)} {Δ : Finset (Xr r)}
    {B C : LAut r} {p : Xr r → Sq k n} {a : Xr r}
    {T : TorusChart r G} {H : Weight r →+ ℤ}
    {U V : Xr r → k → G} {c : Xr r → Xr r}

def heightVec (H : Weight r →+ ℤ) (i : Fin r) : ℤ := H (Pi.single i 1)

theorem dot_height (H : Weight r →+ ℤ) (x : Xr r) :
    PinCheck.dot x (heightVec H) = H x := by
  have he : ∑ i, x i • (Pi.single i (1:ℤ) : Xr r) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have hh := congrArg H he
  rw [map_sum] at hh
  simp only [map_zsmul] at hh
  simpa [PinCheck.dot,heightVec,zsmul_eq_mul] using hh

theorem curve_of_root {Y : k → G} (ht : ∀ t, (T.t t).val = tor w t)
    (hy : RootMap T G a (fun s => (Y s).val)) (hy' : Ray (TSet G w) Y) :
    Curve w a Y := by
  refine ⟨hy'.zero,fun s t => Subtype.ext (hy.2.2.1 s t),hy'.poly,?_⟩
  intro t g h
  have he : g = PinLines.diag T t := Subtype.ext (Units.ext (h.trans (ht t).symm))
  rw [he]
  exact PinLines.scales_of_root hy t

theorem system_of_pairs [IsAlgClosed k] (hg : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (he : ∀ x ∈ Δ, extreme (PinHeight.chamber T H) x)
    (hc : ∀ x ∈ Δ, (x,c x) ∈ R)
    (hp : ∀ x ∈ Δ, PinFlag.FullPair T w x (c x) (p x) (U x) (V x)) :
    PairedFamily w R Δ U V (fun x => PinFlag.coroot T (c x)) c := by
  refine ⟨fun x hx => curve_of_root ht (hp x hx).pos (hp x hx).data.pos,
    fun x hx => curve_of_root ht (hp x hx).neg (hp x hx).data.neg,hc,?_,?_,?_⟩
  · intro x _ z
    exact ht (coEval (c x) z)
  · exact fun x hx => (hp x hx).data.exchange
  · intro x hx y hy hxy s t
    exact Subtype.ext (PinCross.mixed_commute hg ht hreg (he x hx) (hc x hx) (he y hy)
      (hc y hy) (Ne.symm hxy) (hp x hx).pos (hp y hy).neg s t).eq

theorem kernel_of_pairs [IsAlgClosed k] (hg : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (he : ∀ x, x ∈ Δ ↔ extreme (PinHeight.chamber T H) x)
    (hc : ∀ x ∈ Δ, (x,c x) ∈ R)
    (hp : ∀ x ∈ Δ, PinFlag.FullPair T w x (c x) (p x) (U x) (V x))
    (hBC : ∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y)
    (hR : ∀ x y, (x,y) ∈ R → (B x,C y) ∈ R)
    (hs : ∀ x ∈ Δ, B x ∈ Δ) :
    PinGraph.fiber (J G w Δ B U V) = ⊥ := by
  have S := system_of_pairs hg ht hreg (fun x => (he x).mp) hc hp
  have hd : GeneratorDense w Δ U V :=
    PinDense.density hg ht ⟨H,hreg,fun x => (he x).mpr⟩ hp
  apply S.trivial_of_generators hg hBC hR hs (heightVec H) _ hd
  intro x hx
  rw [dot_height]
  exact ((he x).mp hx).1.2

/-- Produce paired simple roots from a pinned model; the projection kernel is trivial. -/
theorem family_kernel [IsAlgClosed k] (hg : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (he : ∀ x, x ∈ Δ ↔ extreme (PinHeight.chamber T H) x)
    (hc : ∀ x ∈ Δ, (x,c x) ∈ R)
    (hp : ∀ x ∈ Δ, pinning G w x (p x))
    (hBC : ∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y)
    (hR : ∀ x y, (x,y) ∈ R → (B x,C y) ∈ R)
    (hs : ∀ x ∈ Δ, B x ∈ Δ) :
    ∃ U V : Xr r → k → G, (∀ x ∈ Δ, PinFlag.FullPair T w x (c x) (p x) (U x) (V x)) ∧
      PinGraph.fiber (J G w Δ B U V) = ⊥ := by
  obtain ⟨u,v,hf⟩ := PinFlag.family hg ht c hc p hp
  exact ⟨u,v,hf,kernel_of_pairs hg ht hreg he hc hf hBC hR hs⟩


end
end PinPair






namespace PinPair
noncomputable section
open Orbit4 PinnedJet PinBundle PinRigidity PinRead PinWord PinKernel MvPolynomial
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)} {Δ : Finset (Xr r)}
    {B C : LAut r} {h : Xr r}
    {U V : Xr r → k → G} {b : Xr r → kˣ → G} {c : Xr r → Xr r}
    {I : Type} {P Q : I → k → G × G}
    {A : Type} {X₀ : A → (Sq k n)ˣ} {o : A}

/-- Each coordinate on the second family is a polynomial of the first family. -/
def SingleRead (Δ : Finset (Xr r)) (B : LAut r) (Y : Xr r → k → G) :=
  ∀ i : Idx n, ∃ p : MP k n, ∀ z ∈ PinWord.family (pairCurves Δ B Y),
    MvPolynomial.eval (point z.1.val) p = point z.2.val i

theorem singleRead_of_entries {Y : Xr r → k → G}
    (h : ∀ i j : Fin n, ∃ p : MP k n, ∀ z ∈ PinWord.family (pairCurves Δ B Y),
      MvPolynomial.eval (point z.1.val) p = z.2.val.val i j) : SingleRead Δ B Y := by
  rintro ⟨a,i,j⟩
  obtain ⟨p,hp⟩ := h i j
  cases a
  · refine ⟨PinDense.rev p,?_⟩
    intro z hz
    change PinDense.ev _ z.1.val = _
    rw [PinDense.ev_rev]
    exact hp z⁻¹ ((family (pairCurves Δ B Y)).inv_mem hz)
  · exact ⟨p,hp⟩

lemma map_read {F : A → G × G} {Y : Xr r → k → G}
    (hr : SingleRead Δ B Y) (hf : ∀ a, F a ∈ family (pairCurves Δ B Y))
    (hx : MapFr X₀ o (fun a => (F a).1.val)) :
    MapFr X₀ o (fun a => (F a).2.val) := by
  intro i
  obtain ⟨p,hp⟩ := hr i
  exact (Fr.poly p (y := fun a => point (F a).1.val) hx).congr (fun a => hp _ (hf a))

lemma paired_torus_poly (hg : Model G w R) (B : LAut r) :
    ∀ i : Idx n, ∃ p : MP k n, ∀ z ∈ pairedT G w B,
      eval (point z.1.val) p = point z.2.val i := by
  have entries (i j : Fin n) : ∃ p : MP k n, ∀ z ∈ pairedT G w B,
      eval (point z.1.val) p = z.2.val.val i j := by
    by_cases hij : i = j
    · subst j
      obtain ⟨p,hp⟩ := PinMatrix.torus_polynomial (k := k) hg.2.2.2.1 (B⁻¹ (w i))
      refine ⟨p,?_⟩
      rintro z ⟨t,ht,hz⟩
      rw [hz,tor,Matrix.diagonal_apply_eq]
      exact hp t z.1.val ht
    · refine ⟨0,?_⟩
      rintro z ⟨_,_,hz⟩
      rw [map_zero,hz,tor,Matrix.diagonal_apply_ne _ hij]
  rintro ⟨a,i,j⟩
  obtain ⟨p,hp⟩ := entries i j
  cases a
  · refine ⟨PinDense.rev p,?_⟩
    intro z hz
    change PinDense.ev _ z.1.val = _
    rw [PinDense.ev_rev]
    exact hp z⁻¹ ((pairedT G w B).inv_mem hz)
  · exact ⟨p,hp⟩

lemma read_torus (hg : Model G w R) {F : A → G × G}
    (hf : ∀ a, F a ∈ pairedT G w B)
    (hx : MapFr X₀ o (fun a => (F a).1.val)) :
    MapFr X₀ o (fun a => (F a).2.val) := by
  intro i
  obtain ⟨p,hp⟩ := paired_torus_poly hg B i
  exact (Fr.poly p (y := fun a => point (F a).1.val) hx).congr (fun a => hp _ (hf a))

lemma tri_flip {l : Fin n → ℤ} {Z : Arr n k} (h : tri l Z) :
    tri (-l) (fun i j => Z j i) := by
  refine ⟨h.1,?_⟩
  exact fun i j hij hle => h.2 j i hij.symm (neg_le_neg_iff.mp hle)

/-- Three independent entries from the left, torus and right factors. -/
abbrev Triples (D : Subgroup (G × G)) (P Q : I → k → G × G) :=
  ↥(family Q) × ↥D × ↥(family P)

variable {D : Subgroup (G × G)}
def word (x : Triples D P Q) : G × G := x.1.val * x.2.1.val * x.2.2.val

lemma word_one : word (1 : Triples D P Q) = 1 := by
  change 1 * 1 * (1 : G × G) = 1
  simp

def CellRead (D : Subgroup (G × G)) (P Q : I → k → G × G) :=
  MapFr (fun x : Triples D P Q => (word x).1.val) 1 (fun x => (word x).2.val)

lemma gauss_read (hg : Model G w R)
    (h : Rules (pairedT G w B) (pairCurves Δ B U) (pairCurves Δ B V))
    (l : Fin n → ℤ)
    (hl : ∀ i a, Lower l (pairCurves Δ B V i a).1.val.val)
    (hr : ∀ i a, Upper l (pairCurves Δ B U i a).1.val.val)
    (hu : SingleRead Δ B U) (hv : SingleRead Δ B V) :
    CellRead (pairedT G w B) (pairCurves Δ B U) (pairCurves Δ B V) := by
  let T := Triples (pairedT G w B) (pairCurves Δ B U) (pairCurves Δ B V)
  let F : T → (Sq k n)ˣ := fun x => (word x).1.val
  let L : T → G × G := fun x => x.1.val
  let M : T → G × G := fun x => x.2.1.val
  let H : T → G × G := fun x => x.2.2.val
  have hL (z) (hz : z ∈ family (pairCurves Δ B V)) : tri l (fun i j => z.1.val.val i j) :=
    lower_tri (lower_family (fstP G) h.invV (l := l) hl z hz)
  have hR (z) (hz : z ∈ family (pairCurves Δ B U)) : tri l (fun i j => z.1.val.val j i) :=
    lower_tri (upper_family (fstP G) h.invU (l := l) hr z hz)
  have hD (z) (hz : z ∈ pairedT G w B) :
      z.1.val.val = Matrix.diagonal (fun i => z.1.val.val i i) := by
    obtain ⟨_,ht,_⟩ := hz
    exact get_diag ht
  obtain ⟨a,b',c'⟩ := PinRead.read_factors (X := F) (o := (1 : T)) (w := l)
    (Y := fun x => (L x).1.val) (B := fun x => (M x).1.val) (Z := fun x => (H x).1.val)
    (fun _ => rfl) (fun x => hL _ x.1.property) (fun x => hR _ x.2.2.property)
    (fun x => tri_flip (hL (L x)⁻¹ ((family _).inv_mem x.1.property)))
    (fun x => tri_flip (hR (H x)⁻¹ ((family _).inv_mem x.2.2.property)))
    (fun x => hD _ x.2.1.property)
    (fun x => hD (M x)⁻¹ ((pairedT G w B).inv_mem x.2.1.property)) rfl
  have left := map_read (F := L) hv (fun x => x.1.property) a
  have mid := read_torus (F := M) (B := B) hg (fun x => x.2.1.property) b'
  have right := map_read (F := H) hu (fun x => x.2.2.property) c'
  exact (left.mul mid).mul right

lemma regular_coord (p : G × G →* G) (h : Rules D P Q)
    (hp : ∀ i, ∃ T, Along (p ∘ Q i) T) (a : Idx n) :
    Regular Q (fun z => point (p z).val a) := by
  rcases a with ⟨b,i,j⟩
  cases b
  · intro x y u
    obtain ⟨q,hq⟩ := regular p hp i j y⁻¹ x⁻¹ u
    refine ⟨q.comp (-Polynomial.X),?_⟩
    intro t
    rw [Polynomial.eval_comp,Polynomial.eval_neg,Polynomial.eval_X,← hq]
    change (p (x * Q u t * y)).val.inv i j = m p _ i j
    have eq : y⁻¹ * Q u (-t) * x⁻¹ = (x * Q u t * y)⁻¹ := by
      rw [mul_inv_rev,mul_inv_rev,h.invV,mul_assoc]
    rw [eq,m,map_inv]
    rfl
  · exact regular p hp i j

lemma regular_eval (p : G × G →* G) (h : Rules D P Q)
    (hp : ∀ i, ∃ T, Along (p ∘ Q i) T) (q : MP k n) :
    Regular Q (fun z => eval (point (p z).val) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using regular_const Q a
  | add f g hf hg =>
    intro x y i
    obtain ⟨a,ha⟩ := hf x y i
    obtain ⟨b,hb⟩ := hg x y i
    refine ⟨a+b,?_⟩
    intro t
    change eval (point (p (x * Q i t * y)).val) (f + g) = _
    rw [map_add,Polynomial.eval_add]
    exact congrArg₂ (· + ·) (ha t) (hb t)
  | mul_X f j hf =>
    simpa only [map_mul,eval_X] using hf.mul (regular_coord p h hp j)

lemma fraction_of_cell [Infinite k] (h : Rules D P Q)
    (hv : ∀ i, (∃ p, Along (fun a => (Q i a).1) p) ∧ (∃ p, Along (fun a => (Q i a).2) p))
    (hr : CellRead D P Q) :
    PinSpread.Fraction (Subgroup.closure (gens D P Q)) := by
  classical
  unfold CellRead PinRead.MapFr PinRead.Fr at hr
  choose p q hq hp using hr
  have hn (i : Idx n) : eval (base k n) (q i) ≠ 0 := by
    have he := hq i
    change eval (point (word (1 : Triples D P Q)).1.val) (q i) ≠ 0 at he
    rw [word_one] at he
    exact he
  have iden (i : Idx n) (z) (hz : z ∈ Subgroup.closure (gens D P Q)) :
      eval (point z.1.val) (p i) = point z.2.val i * eval (point z.1.val) (q i) := by
    have h1 := regular_eval (fstP G) h (fun j => (hv j).1) (p i)
    have h2 := regular_eval (fstP G) h (fun j => (hv j).1) (q i)
    have h3 := regular_coord (sndP G) h (fun j => (hv j).2) i
    apply sub_eq_zero.mp
    refine PinWord.dense h (h1.sub (h3.mul h2)) ?_ hz
    rintro _ ⟨l,hl,d,hd,r,hr',rfl⟩
    exact sub_eq_zero.mpr (hp i (⟨l,hl⟩,⟨d,hd⟩,⟨r,hr'⟩))
  refine ⟨∏ i, q i, fun i => p i * ∏ j ∈ Finset.univ.erase i, q j,?_,?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  intro y i
  rw [map_mul,iden i _ y.property, ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i),
    map_mul]
  ring

/-- Transfer the polynomial readout for the two unipotent factors to the whole graph. -/
theorem PairedFamily.fraction [IsAlgClosed k] (S : PairedFamily w R Δ U V b c) (hg : Model G w R)
    (hBC : ∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y)
    (hR : ∀ x y, (x,y) ∈ R → (B x,C y) ∈ R)
    (hs : ∀ x ∈ Δ, B x ∈ Δ) (h : Xr r) (hpos : ∀ x ∈ Δ, 0 < PinCheck.dot x h)
    (hu : SingleRead Δ B U) (hv : SingleRead Δ B V) :
    PinSpread.Fraction (J G w Δ B U V) := by
  have hr := S.rules hg hBC hR hs
  have hneg (x) (hx : x ∈ Δ) : 0 < PinCheck.dot (-x) (-h) := by
    simpa only [PinCheck.dot,Pi.neg_apply,neg_mul_neg] using hpos x hx
  refine fraction_of_cell hr ?_ (gauss_read hg hr (height w (-h)) ?_ ?_ hu hv)
  · intro i
    exact ⟨(S.neg _ i.property).poly,(S.neg _ (hs _ i.property)).poly⟩
  · intro i a
    exact (S.neg _ i.property).lower hg _ (hneg _ i.property) a
  · intro i a
    exact (S.pos _ i.property).upper hg _ (hpos _ i.property) a

/-- Final bridge from polynomial root-family readout to the original chart. -/
theorem chart_of_reads [IsAlgClosed k] (S : PairedFamily w R Δ U V b c) (hg : Model G w R)
    (hBC : ∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y)
    (hR : ∀ x y, (x,y) ∈ R → (B x,C y) ∈ R)
    (hs : ∀ x ∈ Δ, B x ∈ Δ) (h : Xr r) (hpos : ∀ x ∈ Δ, 0 < PinCheck.dot x h)
    (hd : GeneratorDense w Δ U V) {p : Xr r → Sq k n}
    (hi : ∀ x ∈ Δ, Initial (U x) (p x))
    (hu : SingleRead Δ B U) (hv : SingleRead Δ B V) : PinOpen.ChartFor G w Δ p B := by
  obtain ⟨e,F,hF,he⟩ := PinSpread.spread (J := J G w Δ B U V) hg.2.1
    (fst_dense_of_generators hg B hd) (S.fraction hg hBC hR hs h hpos hu hv)
  refine ⟨1,F,e,by simp,fun x _ y _ _ => map_mul e x y,?_,?_,?_⟩
  · intro m t hm
    obtain ⟨y,hy,hy'⟩ := torus_first hg B hm
    have hmem : (m,y) ∈ J G w Δ B U V := Subgroup.subset_closure (Or.inl hy)
    have hh : e m = y := he ⟨(m,y),hmem⟩
    refine ⟨?_,?_⟩
    · change eval (point m.val) (1 : MP k n) ≠ 0
      simp
    · rw [hh]
      exact hy'
  · intro m _ i
    rw [hF,map_one,one_mul]
  intro x hx i
  have heq : ∀ s j, eval (point (U x s).val) (F j) = point (U (B x) s).val j := by
    intro s j
    have hmem : (U x s,U (B x) s) ∈ J G w Δ B U V :=
      Subgroup.subset_closure (Or.inr (Or.inl ⟨⟨x,hx⟩,s,rfl⟩))
    have hh : e (U x s) = U (B x) s := he ⟨_,hmem⟩
    rw [hF,hh]
  have h1 : jet (base k n) (dir (p x)) 1 = 0 := by
    simpa using jet_C (base k n) (dir (p x)) 1
  rw [h1,zero_mul,add_zero,map_one,one_mul]
  exact PinGraph.jet_curve (S.pos x hx).zero (hi _ hx) (hi _ (hs _ hx)) F heq i


end
end PinPair





namespace PinPair
noncomputable section
open Orbit4 PinnedJet PinBundle PinRigidity
open FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)} {Δ : Finset (Xr r)}
    {B C : LAut r} {p : Xr r → Sq k n}
    {T : TorusChart r G} {H : Weight r →+ ℤ}
    {U V : Xr r → k → G} {c : Xr r → Xr r}

theorem chart_of_pairs [IsAlgClosed k] (hg : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (he : ∀ x, x ∈ Δ ↔ extreme (PinHeight.chamber T H) x)
    (hc : ∀ x ∈ Δ, (x,c x) ∈ R)
    (hp : ∀ x ∈ Δ, PinFlag.FullPair T w x (c x) (p x) (U x) (V x))
    (hBC : ∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y)
    (hR : ∀ x y, (x,y) ∈ R → (B x,C y) ∈ R)
    (hs : ∀ x ∈ Δ, B x ∈ Δ) (hu : SingleRead Δ B U) (hv : SingleRead Δ B V) :
    PinOpen.ChartFor G w Δ p B := by
  have S := system_of_pairs hg ht hreg (fun x => (he x).mp) hc hp
  have hd : GeneratorDense w Δ U V :=
    PinDense.density hg ht ⟨H,hreg,fun x => (he x).mpr⟩ hp
  refine chart_of_reads S hg hBC hR hs (heightVec H) ?_ hd (fun x hx => (hp x hx).data.start) hu hv
  intro x hx
  rw [dot_height]
  exact ((he x).mp hx).1.2

/-- For each pinned model it suffices to read the two unipotent families. -/
theorem chart_and_generators [IsAlgClosed k] (hg : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (he : ∀ x, x ∈ Δ ↔ extreme (PinHeight.chamber T H) x)
    (hc : ∀ x ∈ Δ, (x,c x) ∈ R)
    (hp : ∀ x ∈ Δ, pinning G w x (p x))
    (hBC : ∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y)
    (hR : ∀ x y, (x,y) ∈ R → (B x,C y) ∈ R)
    (hs : ∀ x ∈ Δ, B x ∈ Δ)
    (readout : ∀ U V : Xr r → k → G, (∀ x ∈ Δ, PinFlag.FullPair T w x (c x) (p x) (U x) (V x)) →
      PinGraph.fiber (J G w Δ B U V) = ⊥ → SingleRead Δ B U ∧ SingleRead Δ B V) :
    PinOpen.ChartFor G w Δ p B ∧ DenseGenerators G w Δ p := by
  obtain ⟨u,v,hf,hk⟩ := family_kernel hg ht hreg he hc hp hBC hR hs
  obtain ⟨hu,hv⟩ := readout u v hf hk
  refine ⟨chart_of_pairs hg ht hreg he hc hf hBC hR hs hu hv,?_⟩
  exact ⟨u,v,fun x => PinFlag.coroot T (c x),fun x hx => (hf x hx).data,
    PinDense.density hg ht ⟨H,hreg,fun x => (he x).mpr⟩ hf⟩

end
end PinPair






namespace PinFinish
noncomputable section
open Orbit4 PinnedJet PinBundle PinRigidity PinKernel PinPair PinWord FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (Sq K n)ˣ}
    {T : TorusChart r G} {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)}
    {Δ : Finset (Xr r)} {p : Xr r → Sq K n} {b : Xr r → Xr r}
    {u v : Xr r → K → G} {B C : LAut r} {H : Weight r →+ ℤ}

omit [IsAlgClosed K] in
theorem raises_lower (s : Xr r) (y : G) (hl : Lower (height w s) y.val.val) :
    PinPeel.raises w s y := by
  intro i j hij
  have hn : height w s j < height w s i := by
    by_contra! he
    apply hij
    rw [Matrix.sub_apply,hl i j he,Matrix.one_apply,sub_self]
  have eq : pairing (w i - w j) s = height w s i - height w s j := by
    simp only [height,pairing,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [eq]
  omega

theorem read_one {Y : Xr r → K → G}
    (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t) (s : Xr r)
    (hr : ∀ x, Positive T G x → PinMatch.Linked T (PinPair.J G w Δ B u v) x)
    (hk : PinGraph.fiber (PinPair.J G w Δ B u v) = ⊥)
    (hh : ∀ i : ↥Δ, ∀ a : K, pairCurves Δ B Y i a ∈ PinPair.J G w Δ B u v)
    (hi : ∀ i : ↥Δ, ∀ a : K, (pairCurves Δ B Y i a)⁻¹ = pairCurves Δ B Y i (-a))
    (hl : ∀ i : ↥Δ, ∀ a : K, Lower (height w s) (Y i.val a).val.val) :
    SingleRead Δ B Y := by
  have hs : family (pairCurves Δ B Y) ≤ PinPair.J G w Δ B u v := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,a,rfl⟩
    exact hh i a
  intro i
  obtain ⟨P,hP⟩ := PinPeel.single_read (J := PinPair.J G w Δ B u v) h ht s hr hk i
  refine ⟨P,?_⟩
  intro z hz
  apply hP z (hs hz)
  exact raises_lower s z.1 (lower_family (fstP G) hi hl z hz)

set_option maxHeartbeats 900000 in
theorem side (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hr : ∀ a, Positive T G a → H a ≠ 0)
    (he : ∀ a, a ∈ Δ ↔ extreme (PinHeight.chamber T H) a)
    (hm : ∀ a ∈ Δ, ∃ d, (a,d) ∈ R)
    (hBC : ∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y)
    (hR : ∀ x y, (x,y) ∈ R → (B x,C y) ∈ R)
    (hs : ∀ a ∈ Δ, B a ∈ Δ) :
    Lines G w Δ ∧ ∀ q : Xr r → Sq K n, (∀ x ∈ Δ, pinning G w x (q x)) →
      PinOpen.ChartFor G w Δ q B ∧ DenseGenerators G w Δ q := by
  classical
  refine ⟨PinLines.lines h hm,?_⟩
  intro q hq
  have pick (a) : ∃ d, a ∈ Δ → (a,d) ∈ R := by
    by_cases ha : a ∈ Δ
    · obtain ⟨d,hd⟩ := hm a ha
      exact ⟨d,fun _ => hd⟩
    · exact ⟨0,fun e => False.elim (ha e)⟩
  choose c hc using pick
  apply chart_and_generators h ht hr he hc hq hBC hR hs
  intro U V hp hk
  have hrts := PinMatch.matched (PinLines.geom h) H hr (fun a => (he a).mpr) hs hp
  have S := system_of_pairs h ht hr (fun x => (he x).mp) hc hp
  have rules := S.rules h hBC hR hs
  let s := heightVec H
  have pos (a) (ha : a ∈ Δ) : 0 < PinCheck.dot a s := by
    rw [show s = heightVec H from rfl,dot_height]
    exact ((he a).mp ha).1.2
  have neg (x) (hx : x ∈ Δ) : 0 < PinCheck.dot (-x) (-s) := by
    simpa only [PinCheck.dot,Pi.neg_apply,neg_mul_neg] using pos x hx
  constructor
  · refine read_one h ht s hrts hk ?_ rules.invU ?_
    · exact fun i a => Subgroup.subset_closure (Or.inr (Or.inl ⟨i,a,rfl⟩))
    · exact fun i a => (S.pos _ i.property).lower h s (pos _ i.property) a
  · refine read_one h ht (-s) hrts hk ?_ rules.invV ?_
    · exact fun i a => Subgroup.subset_closure (Or.inr (Or.inr ⟨i,a,rfl⟩))
    · exact fun i a => (S.neg _ i.property).lower h (-s) (neg _ i.property) a



end
end PinFinish
namespace PinFinish
open PinBundle PinnedJet PinRigidity ResearchSupport.Defs.Ramanujan.PinOnlyC3

set_option maxHeartbeats 1300000 in
theorem verified_geometry : Geometry := by
  classical
  intro r D v B C pos simples hreg hp hs
  have hsi (x y) : ((B⁻¹ x,C⁻¹ y) ∈ D ↔ (x,y) ∈ D) ∧
      ((B⁻¹ x,C⁻¹ y) ∈ pos ↔ (x,y) ∈ pos) := by
    have eq := hs (B⁻¹ x) (C⁻¹ y)
    erw [B.apply_symm_apply,C.apply_symm_apply] at eq
    exact ⟨eq.1.symm,eq.2.symm⟩
  have simple (x y) : (B x,C y) ∈ simples ↔ (x,y) ∈ simples := by
    simp only [simples,Finset.mem_filter,show (B x,C y) ∈ pos ↔ (x,y) ∈ pos from (hs x y).2]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro z ⟨s,u⟩ hs' ⟨t,a⟩ ht' he
      apply z _ ((hs s u).2.mpr hs') _ ((hs t a).2.mpr ht')
      change x = s+t at he
      change B x = B s+B t
      rw [he,map_add]
    · rintro z ⟨s,u⟩ hs' ⟨t,a⟩ ht' he
      apply z _ ((hsi s u).2.mpr hs') _ ((hsi t a).2.mpr ht')
      change B x = s+t at he
      change x = B⁻¹ s+B⁻¹ t
      rw [← map_add, ← he]
      exact (B.symm_apply_apply x).symm
  have inside (u) (hu : u ∈ simples) : u ∈ D := by
    simp only [simples,pos,Finset.mem_filter] at hu
    exact hu.1.1
  have ch : simples = PinHeight.chosen D v := by
    ext z
    simp only [simples,pos,PinHeight.chosen,Finset.mem_filter]
  constructor
  · intro K fld alg m G w _ h
    obtain ⟨T,ht⟩ := PinLines.torus h
    have hreg' := (PinHeight.primary h ht v hreg).1
    refine side h ht hreg' (by rw [ch]; exact PinExtreme.primary_iff h ht v hreg) ?_ hp
      (fun x y => (hs x y).1.mpr) ?_
    · intro x hx
      obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j,inside _ hu⟩
    · intro x hx
      obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨(B i,C j),(simple i j).mpr hu,rfl⟩
  · intro K fld alg m G w _ h
    obtain ⟨T,ht⟩ := PinLines.torus h
    have hreg' := (PinHeight.dual h ht v hreg).1
    refine side (B := C) (C := B) h ht hreg' (by rw [ch]; exact PinExtreme.dual_iff h ht v hreg) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i,Finset.mem_image.mpr ⟨(i,j),inside _ hu,rfl⟩⟩
    · intro x y
      exact (pairing_comm (C x) (B y)).trans ((hp y x).trans (pairing_comm y x))
    · intro x y hh
      exact PinHeight.swap_iff.mpr ((hs y x).1.mpr (PinHeight.swap_iff.mp hh))
    · intro x hx
      obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨(B i,C j),(simple i j).mpr hu,rfl⟩

end PinFinish

theorem Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions : (by
  classical
  exact
    ∀ (Γ : Type) [Group Γ] (r : ℕ),
    let J := Fin r
    let X := J → ℤ
    let pair := fun a b : X => ∑ i, a i * b i
    ∀ (D : Finset (X × X)) (h : X) (d c : Γ →* (X ≃ₗ[ℤ] X)),
    let pos := D.filter fun u => 0 < pair u.1 h
    let base := pos.filter fun u => ∀ x ∈ pos, ∀ y ∈ pos, u.1 ≠ x.1 + y.1
    let realize := fun (R : Finset (X × X)) (Δ : Finset X) (a : Γ →* (X ≃ₗ[ℤ] X)) =>
      ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ),
      let M := fun m : ℕ => Matrix (Fin m) (Fin m) k
      let Z := fun m : ℕ => Bool × Fin m × Fin m
      let ev := fun (t : J → kˣ) (x : X) => ∏ i, t i ^ x i
      let T := fun {m : ℕ} (w : Fin m → X) (t : J → kˣ) =>
        Matrix.diagonal fun i => (ev t (w i)).val
      let coord := fun {m : ℕ} (a b : M m) (i : Z m) =>
        if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
      let pt := fun {m : ℕ} (x : (M m)ˣ) => coord x.val x.inv
      let diff := fun {m : ℕ} (f : MvPolynomial (Z m) k) (t : M m) =>
        (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
          (fun i => Polynomial.C (coord (1 : M m) 1 i) +
            (Polynomial.X : Polynomial k) * Polynomial.C (coord t (-t) i)) f).coeff 1
      let pin := fun {m : ℕ} (H : Subgroup (M m)ˣ) (w : Fin m → X) a (t : M m) =>
        t ≠ 0 ∧ (∀ i j, t i j ≠ 0 → w i - w j = a) ∧
        ∀ f, (∀ x ∈ H, MvPolynomial.eval (pt x) f = 0) → diff f t = 0
      let integral := fun {m : ℕ} (H : Subgroup (M m)ˣ) =>
        ∃ S : Set (MvPolynomial (Z m) ℤ), ∀ x : (M m)ˣ, (x ∈ H ↔
          ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom k) (pt x) f = 0)
      let model := fun {m : ℕ} (G : Subgroup (M m)ˣ) (w : Fin m → X) (D : Finset (X × X)) =>
        let van := fun f : MvPolynomial (Z m) k => ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0
        let root := fun a : X => a ≠ 0 ∧ ∃ A, pin G w a A
        (∀ f h, van (f*h) → van f ∨ van h) ∧
        (∀ g : (M m)ˣ, (∀ f, van f → MvPolynomial.eval (pt g) f = 0) → g ∈ G) ∧
        (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^m = 0) → N = ⊥) ∧
        (∀ a : X, ∃ e : Fin m → ℤ, ∀ j, a j = ∑ i, e i * w i j) ∧
        (∀ t, ∃ g ∈ G, g.val = T w t) ∧
        (∀ g ∈ G, (∀ t, Commute g.val (T w t)) → ∃ t, g.val = T w t) ∧
        (∀ a b : X, (a,b) ∈ D ↔ root a ∧ pair a b = 2 ∧
          ∃ g ∈ G, ∀ t, g.val * T w t * g.inv =
            T w (fun i => t i / ev t a ^ b i))
      ∀ (G : Subgroup (M n)ˣ) (w : Fin n → X),
      let frame := fun p : X → M n => ∀ x ∈ Δ, pin G w x (p x)
      let overPrime := fun p : X → M n =>
        ∀ x ∈ Δ, ∀ i j, ∃ b : ℤ, (b : k) = p x i j
      let poly := fun (α : Γ →* MulAut G) (F : Γ → Z n → MvPolynomial (Z n) k) =>
        ∀ g (x : G) j, MvPolynomial.eval (pt x.val) (F g j) = pt (α g x).val j
      let liftPin := fun (p : X → M n) (α : Γ →* MulAut G) =>
        (∀ g (x : G) t, x.val.val = T w t →
          (α g x).val.val = T (fun i => a g⁻¹ (w i)) t) ∧
        ∃ F, poly α F ∧ ∀ g, ∀ x ∈ Δ, ∀ i j,
          diff (F g (true,i,j)) (p x) = p (a g x) i j
      0 < n → model G w R →
      (∃ p, frame p ∧ (ringChar k ≠ 0 → integral G → overPrime p)) ∧
      ∀ p, frame p → ∃ α : Γ →* MulAut G,
        liftPin p α ∧ (∀ β, liftPin p β → β = α) ∧
        Finite ↥(α.range) ∧ (∀ g, α g = 1 ↔ a g = 1) ∧
        (∀ F, poly α F → ∀ g, ∀ x ∈ Δ, ∀ i j,
          diff (F g (true,i,j)) (p x) = p (a g x) i j ∧
          ∀ t, pin G w x t → a g x = x → diff (F g (true,i,j)) t = t i j) ∧
        (ringChar k ≠ 0 → integral G → overPrime p →
          ∃ Q : Γ → Z n → MvPolynomial (Z n) ℤ, ∀ g (x : G) j,
            MvPolynomial.eval₂ (Int.castRingHom k) (pt x.val) (Q g j) = pt (α g x).val j)
    Finite ↥(d.range) →
    (∀ x ∈ D, pair x.1 h ≠ 0) →
    (∀ g x y, pair (d g x) (c g y) = pair x y) →
    (∀ g x y, ((d g x,c g y) ∈ D ↔ (x,y) ∈ D) ∧
      ((d g x,c g y) ∈ pos ↔ (x,y) ∈ pos)) →
    Finite ↥(c.range) ∧ (∀ g, d g = 1 ↔ c g = 1) ∧
    (∀ g x y, (d g x,c g y) ∈ base ↔ (x,y) ∈ base) ∧
    (∃ h₀ : X, (∀ g, c g h₀ = h₀) ∧
      (∀ u ∈ D, pair u.1 h₀ ≠ 0 ∧ (0 < pair u.1 h₀ ↔ u ∈ pos)) ∧
      ∀ (m : ℕ) (w v : Fin m → X) (σ τ : Γ →* Equiv.Perm (Fin m)),
        (∀ g i, w (σ g i) = d g (w i)) → (∀ g i, v (τ g i) = c g (v i)) →
        (∀ g i, pair (w (σ g i)) h₀ = pair (w i) h₀) ∧
        (∀ g i j, pair (w (σ g i)) (v (τ g j)) = pair (w i) (v j))) ∧
    realize D (base.image Prod.fst) d ∧
    realize (D.image Prod.swap) (base.image Prod.snd) c) := by
  exact PinRigidity.from_geometry PinFinish.verified_geometry
