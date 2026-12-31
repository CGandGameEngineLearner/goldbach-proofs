import Mathlib

namespace SatakeGen
noncomputable section
open scoped Classical
variable {M : Type} [Group M] {D : Subgroup M}
variable {E : Type} [AddCommGroup E] [Module ℂ E]

def q (D : Subgroup M) (x : M) : M ⧸ D := x

theorem qr (a : M ⧸ D) : q D (Quotient.out a) = a := Quotient.out_eq a

theorem shift {x y : M} (h : q D x = q D y) : ∃ k ∈ D, y = x*k :=
  ⟨_, QuotientGroup.eq.mp h, (mul_inv_cancel_left x y).symm⟩

theorem qm (x : M) {k : M} (hk : k ∈ D) : q D (x*k) = q D x := by
  symm
  apply QuotientGroup.eq.mpr
  simpa using hk

def bi (D : Subgroup M) (f : M → ℂ) :=
  (∀ x, ∀ k ∈ D, f (k*x) = f x ∧ f (x*k) = f x) ∧
  (Function.support (fun a : M ⧸ D => f (Quotient.out a))).Finite

theorem same {f : M → ℂ} (hf : bi D f) {x y : M} (h : q D x = q D y) : f x = f y := by
  obtain ⟨k,hk,rfl⟩ := shift h
  exact (hf.1 x k hk).2.symm

def supp (D : Subgroup M) (f : M → ℂ) (hf : bi D f) := hf.2.toFinset

theorem mem {f : M → ℂ} (hf : bi D f) (x : M) : q D x ∈ supp D f hf ↔ f x ≠ 0 := by
  simp only [supp, Set.Finite.mem_toFinset, Function.mem_support, same hf (qr (q D x))]

def total (D : Subgroup M) (f : M → ℂ) (W : M → E) :=
  ∑ᶠ a : M ⧸ D, f (Quotient.out a) • W (Quotient.out a)

theorem restrictSum {I : Type} (A : Finset I) (p : I → M) (hi : Set.InjOn (fun i => q D (p i)) ↑A)
    {f : M → ℂ} (hf : bi D f) (hc : ∀ x, f x ≠ 0 → ∃ i ∈ A, q D (p i) = q D x)
    (W : M → E) (hw : ∀ x y, q D x = q D y → W x = W y) :
    total D f W = ∑ i ∈ A, f (p i) • W (p i) := by
  unfold total
  rw [finsum_eq_sum_of_support_subset _ (s := A.image (fun i => q D (p i))) (by
    intro a ha
    obtain ⟨i,hi',he⟩ := hc (Quotient.out a) (by
      intro h; exact ha (by simp [h]))
    exact Finset.mem_image.mpr ⟨i,hi',he.trans (qr a)⟩), Finset.sum_image hi]
  exact Finset.sum_congr rfl fun i _ => by rw [same hf (qr (q D (p i))), hw _ _ (qr (q D (p i)))]

theorem basic {f : M → ℂ} (hf : bi D f) (W : M → E) :
    total D f W = ∑ a ∈ supp D f hf, f (Quotient.out a) • W (Quotient.out a) := by
  apply finsum_eq_sum_of_support_subset
  intro a ha
  change a ∈ supp D f hf
  simp only [supp, Set.Finite.mem_toFinset, Function.mem_support]
  intro h
  exact ha (by change f (Quotient.out a) = 0 at h; simp [h])

theorem translate {f : M → ℂ} (hf : bi D f) {k : M} (hk : k ∈ D)
    (W : M → E) (hw : ∀ x y, q D x = q D y → W x = W y) :
    total D f (fun y => W (k*y)) = total D f W := by
  rw [basic hf, restrictSum (supp D f hf) (fun a => k * Quotient.out a) (D := D) (by
    intro i _ j _ h
    change k • q D (Quotient.out i) = k • q D (Quotient.out j) at h
    rw [qr,qr] at h
    simpa using congrArg (fun a : M ⧸ D => k⁻¹ • a) h) hf (by
      intro x hx
      refine ⟨_,(mem hf (k⁻¹*x)).mpr (by rw [(hf.1 _ _ (D.inv_mem hk)).1]; exact hx),?_⟩
      change k • q D (Quotient.out (q D (k⁻¹*x))) = q D x
      rw [qr]; change q D (k*(k⁻¹*x)) = _; rw [mul_inv_cancel_left]) W hw]
  exact Finset.sum_congr rfl fun i _ => by rw [(hf.1 _ k hk).1]

def cv (D : Subgroup M) (f g : M → ℂ) (x : M) :=
  ∑ᶠ a : M ⧸ D, f (Quotient.out a) * g ((Quotient.out a)⁻¹*x)

theorem cvsum {f : M → ℂ} (hf : bi D f) (g : M → ℂ) (x : M) :
    cv D f g x = ∑ a ∈ supp D f hf, f (Quotient.out a) * g ((Quotient.out a)⁻¹*x) :=
  basic hf (fun y => g (y⁻¹*x))

theorem cvbi {f g : M → ℂ} (hf : bi D f) (hg : bi D g) : bi D (cv D f g) := by
  constructor
  · intro x k hk
    constructor
    · have h := translate hf hk (fun y => g (y⁻¹*(k*x))) (by
        intro y z e
        obtain ⟨j,hj,rfl⟩ := shift e
        rw [mul_inv_rev, mul_assoc, (hg.1 _ _ (D.inv_mem hj)).1])
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h
      exact h.symm
    · unfold cv
      apply congrArg finsum
      funext a
      rw [← mul_assoc, (hg.1 _ k hk).2]
  · refine ((supp D f hf).finite_toSet.biUnion (fun a _ =>
      ((supp D g hg).finite_toSet.image (fun c => (Quotient.out a : M) • c)))).subset ?_
    intro c hc
    change cv D f g (Quotient.out c) ≠ 0 at hc
    rw [cvsum hf] at hc
    obtain ⟨a,ha,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    refine Set.mem_iUnion₂.mpr ⟨a,ha,_,(mem hg _).mpr (right_ne_zero_of_mul hn),?_⟩
    change q D (Quotient.out a * ((Quotient.out a)⁻¹ * Quotient.out c)) = c
    rw [mul_inv_cancel_left, qr]

theorem cvtotal {f g : M → ℂ} (hf : bi D f) (hg : bi D g)
    (W : M → E) (hw : ∀ x y, q D x = q D y → W x = W y) :
    total D (cv D f g) W = ∑ a ∈ supp D f hf, f (Quotient.out a) •
      total D g (fun y => W (Quotient.out a * y)) := by
  let C := supp D (cv D f g) (cvbi hf hg)
  let A := C ∪ (supp D f hf).biUnion (fun a => (supp D g hg).image (fun c => (Quotient.out a : M) • c))
  have hi : Set.InjOn (fun a : M ⧸ D => q D (Quotient.out a)) ↑A := by
    intro a _ c _ h; simpa only [qr] using h
  rw [restrictSum A Quotient.out hi (cvbi hf hg) (by
    intro x hx; exact ⟨_,Finset.mem_union_left _ ((mem (cvbi hf hg) x).mpr hx),qr _⟩) W hw]
  simp only [cvsum hf, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  let t : M := Quotient.out a
  have eq (c : M ⧸ D) : q D (t⁻¹ * Quotient.out c) = t⁻¹ • c := by
    change t⁻¹ • q D (Quotient.out c) = _
    rw [qr]
  have inj : Set.InjOn (fun c : M ⧸ D => q D (t⁻¹ * Quotient.out c)) ↑A := by
    intro i _ j _ h
    simp only [eq] at h
    simpa using congrArg (fun a : M ⧸ D => t • a) h
  have cov (x : M) (hx : g x ≠ 0) : ∃ i ∈ A, q D (t⁻¹ * Quotient.out i) = q D x := by
    refine ⟨t • q D x, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨a,ha,Finset.mem_image.mpr ⟨_,(mem hg x).mpr hx,rfl⟩⟩), ?_⟩
    rw [eq, inv_smul_smul]
  rw [restrictSum A (fun c => t⁻¹ * Quotient.out c) inj hg cov (fun y => W (t*y)) (by
    intro x y h; exact hw _ _ (congrArg (fun c : M ⧸ D => t • c) h)), Finset.smul_sum]
  simp only [t, mul_inv_cancel_left]


theorem addTotal {f g : M → ℂ} (hf : bi D f) (hg : bi D g) (W : M → E) :
    total D (f+g) W = total D f W + total D g W := by
  have fin (u : M → ℂ) (hu : bi D u) : (Function.support (fun a : M ⧸ D => u (Quotient.out a) • W (Quotient.out a))).Finite := by
    refine hu.2.subset ?_
    intro a ha h
    change u (Quotient.out a) = 0 at h
    exact ha (by simp [h])
  unfold total
  simp only [Pi.add_apply, add_smul]
  exact finsum_add_distrib (fin f hf) (fin g hg)

theorem scaleTotal {f : M → ℂ} (hf : bi D f) (c : ℂ) (W : M → E) :
    total D (c • f) W = c • total D f W := by
  rw [basic hf, Finset.smul_sum]
  unfold total
  rw [finsum_eq_sum_of_support_subset _ (s := supp D f hf) (by
    intro a ha; change a ∈ supp D f hf
    simp only [supp, Set.Finite.mem_toFinset, Function.mem_support]; intro h
    change f (Quotient.out a) = 0 at h; exact ha (by simp [h]))]
  simp only [Pi.smul_apply, smul_assoc]

end
end SatakeGen
open SatakeGen

theorem Conjectures.LanglandsBridges.BridgeV1SatakeConvolutionGenerators : (by
  classical
  exact
    ∀ (M Λ V : Type) [Group M] [AddCommGroup Λ] [AddCommGroup V] [Module ℂ V]
      (D U : Subgroup M) (b : Multiplicative Λ →* M)
      (d z : Multiplicative Λ →* ℂˣ)
      (π : Representation ℂ M V) (v : V) (S : Set (M → ℂ)),
    let r := fun a : M ⧸ D => Quotient.out a
    let s := fun a : ↥U ⧸ (D.comap U.subtype) => (Quotient.out a).val
    let good := fun h : M → ℂ =>
      (∀ x, ∀ k ∈ D, h (k*x) = h x ∧ h (x*k) = h x) ∧
      (Function.support (fun a => h (r a))).Finite
    let conv := fun (f g : M → ℂ) (x : M) => ∑ᶠ a, f (r a) * g ((r a)⁻¹*x)
    let one := Set.indicator (D : Set M) (fun _ => (1 : ℂ))
    let sat := fun (h : M → ℂ) (l : Λ) =>
      (d (Multiplicative.ofAdd l) : ℂ) *
        ∑ᶠ a, h (b (Multiplicative.ofAdd l) * s a)
    let val := fun h => ∑ᶠ l, sat h l * (z (Multiplicative.ofAdd l) : ℂ)
    let act := fun (h : M → ℂ) (u : V) => ∑ᶠ a, h (r a) • π (r a) u
    (∀ l, ∀ u ∈ U, (b l)⁻¹ * u * b l ∈ U) →
    (∀ x : M, ∃ l, ∃ u ∈ U, ∃ k ∈ D, x = b l * u * k) →
    (∀ i j, ∀ a ∈ U, ∀ c ∈ U, (b i * a)⁻¹ * (b j * c) ∈ D → i = j) →
    (∀ k ∈ D, π k v = v) →
    (∀ h ∈ S, good h ∧ act h v = val h • v) →
    (∀ C : Set (M → ℂ), S ⊆ C → one ∈ C →
      (∀ f ∈ C, ∀ g ∈ C, f + g ∈ C) →
      (∀ a : ℂ, ∀ f ∈ C, a • f ∈ C) →
      (∀ f ∈ C, ∀ g ∈ C, conv f g ∈ C) →
      ∀ h, good h → h ∈ C) →
    (∀ f g, good f → good g → good (conv f g) ∧
      val (conv f g) = val f * val g ∧ act (conv f g) v = act f (act g v)) ∧
    ∀ h, good h → (Function.support (sat h)).Finite ∧ act h v = val h • v ∧
      ∀ T : Finset M, (∀ x ∈ T, ∀ y ∈ T, x⁻¹*y ∈ D → x = y) →
        (∀ x, h x ≠ 0 → ∃ y ∈ T, y⁻¹*x ∈ D) →
        (∑ x ∈ T, h x • π x v) = val h • v) := by
  classical
  intro M Λ V _ _ _ _ D U b d z π v S r s good conv one sat val act hn hd hu hv hs gen
  let J := D.comap U.subtype
  let B := fun l : Λ => b (Multiplicative.ofAdd l)
  let P := fun p : Λ × (U ⧸ J) => B p.1 * s p.2
  have su (a : U ⧸ J) : s a ∈ U := (Quotient.out a).property
  have inj : Function.Injective (fun p => q D (P p)) := by
    rintro ⟨i,a⟩ ⟨j,c⟩ h
    have he : (B i * s a)⁻¹ * (B j * s c) ∈ D := QuotientGroup.eq.mp h
    have hij : i = j := congrArg Multiplicative.toAdd (hu _ _ _ (su a) _ (su c) he)
    subst j
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at he
    have e : q J (Quotient.out a) = q J (Quotient.out c) := QuotientGroup.eq.mpr he
    rw [qr,qr] at e
    rw [e]
  have onto (x : M) : ∃ p, q D (P p) = q D x := by
    obtain ⟨i,u,h,k,hk,rfl⟩ := hd x
    let a : U := ⟨u,h⟩
    obtain ⟨j,hj,he⟩ := shift (qr (q J a))
    refine ⟨(i.toAdd,q J a),?_⟩
    rw [qm _ hk]
    have eu : u = s (q J a) * (j : M) := congrArg Subtype.val he
    change q D (b i * s (q J a)) = q D (b i * u)
    rw [eu, ← mul_assoc, qm _ (show (j : M) ∈ D from hj)]
  choose coord hc using fun a : M ⧸ D => onto (r a)
  have cr (a : M ⧸ D) : q D (P (coord a)) = a := (hc a).trans (qr a)
  have cp (p) : coord (q D (P p)) = p := inj (cr _)
  let χ := fun i : Multiplicative Λ => (d i : ℂ) * (z i : ℂ)
  let W := fun x : M => χ (Multiplicative.ofAdd (coord (q D x)).1)
  have wq (x y : M) (e : q D x = q D y) : W x = W y := by unfold W; rw [e]
  have wb (i) (u : M) (h : u ∈ U) : W (b i * u) = χ i := by
    let a : U := ⟨u,h⟩
    obtain ⟨j,hj,he⟩ := shift (qr (q J a))
    have eu : u = s (q J a) * (j : M) := congrArg Subtype.val he
    unfold W
    rw [eu, ← mul_assoc, qm _ (show (j : M) ∈ D from hj)]
    change χ (Multiplicative.ofAdd (coord (q D (P (i.toAdd,q J a)))).1) = _
    rw [cp]; rfl
  have wt (i) (u : M) (h : u ∈ U) (x : M) : W (b i*u*x) = χ i * W x := by
    obtain ⟨j,c,hc',k,hk,rfl⟩ := hd x
    have e : b i*u*(b j*c*k) = b (i*j) * ((b j)⁻¹*u*b j*c) * k := by rw [map_mul]; group
    rw [e, wq _ _ (qm _ hk), wq (b j*c*k) _ (qm _ hk), wb _ _ (U.mul_mem (hn j u h) hc'), wb _ _ hc']
    simp only [χ,map_mul,Units.val_mul]; ring
  have formula (f) (hf : bi D f) : (Function.support (sat f)).Finite ∧ val f = total D f W := by
    let R := (supp D f hf).image coord
    let L := R.image Prod.fst
    let A := R.image Prod.snd
    have cover (p) (hp : f (P p) ≠ 0) : p ∈ L ×ˢ A := by
      have hr : p ∈ R := Finset.mem_image.mpr ⟨_,(mem hf _).mpr hp,cp p⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hr,Finset.mem_image_of_mem _ hr⟩
    have row (l : Λ) : sat f l = (d (Multiplicative.ofAdd l) : ℂ) * ∑ a ∈ A, f (P (l,a)) := by
      apply congrArg (fun t : ℂ => (d (Multiplicative.ofAdd l) : ℂ)*t)
      apply finsum_eq_sum_of_support_subset
      intro a ha; exact (Finset.mem_product.mp (cover (l,a) ha)).2
    have sub : Function.support (sat f) ⊆ ↑L := by
      intro l hl
      by_contra he
      apply hl
      rw [row,Finset.sum_eq_zero (fun a _ => by
        by_contra h; exact he (Finset.mem_product.mp (cover (l,a) h)).1),mul_zero]
    refine ⟨L.finite_toSet.subset sub,?_⟩
    unfold val
    rw [finsum_eq_sum_of_support_subset _ (s := L) (by intro l h; exact sub (left_ne_zero_of_mul h)),
      restrictSum (L ×ˢ A) P inj.injOn hf (by
        intro x hx; obtain ⟨p,e⟩ := onto x
        exact ⟨p,cover p (by rw [same hf e]; exact hx),e⟩) W wq, Finset.sum_product]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [row, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [P,B,wb _ _ (su a),χ,smul_eq_mul]; ring
  let Y := fun x => π x v
  have yq (x y : M) (e : q D x = q D y) : Y x = Y y := by
    obtain ⟨k,hk,rfl⟩ := shift e
    simp [Y,map_mul,hv k hk]
  have prod (f g) (hf : bi D f) (hg : bi D g) : bi D (conv f g) ∧
      val (conv f g) = val f * val g ∧ act (conv f g) v = act f (act g v) := by
    refine ⟨cvbi hf hg,?_,?_⟩
    · change val (cv D f g) = val f * val g
      rw [(formula _ (cvbi hf hg)).2,(formula _ hf).2,(formula _ hg).2]
      change total D (cv D f g) W = _
      rw [cvtotal hf hg W wq,basic hf,Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      obtain ⟨i,u,hu',k,hk,he⟩ := hd (Quotient.out a)
      rw [he,wq _ _ (qm _ hk),wb i u hu']
      have h : total D g (fun y => W (b i*u*k*y)) = χ i * total D g W := by
        conv_rhs => rw [← translate hg hk W wq]
        rw [basic hg,basic hg,Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc (b i*u),wt i u hu']; simp only [smul_eq_mul]; ring
      rw [h]
      exact (mul_assoc (f (b i*u*k)) (χ i) (total D g W)).symm
    · change total D (cv D f g) Y = total D f (fun x => π x (total D g Y))
      rw [cvtotal hf hg Y yq,basic hf]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [basic hg,basic hg]
      simp [Y,map_mul, map_sum]
  refine ⟨prod,?_⟩
  let C := {f | bi D f ∧ total D f Y = total D f W • v}
  have eig (f) : f ∈ C ↔ good f ∧ act f v = val f • v := by
    constructor
    · rintro ⟨hf,h⟩; exact ⟨hf,by rw [(formula f hf).2]; exact h⟩
    · rintro ⟨hf,h⟩; exact ⟨hf,by rw [← (formula f hf).2]; exact h⟩
  have unit : one ∈ C := by
    have nz (x) (h : one x ≠ 0) : x ∈ D := by
      by_contra hn'; exact h (Set.indicator_of_notMem hn' _)
    have ho : bi D one := by
      constructor
      · intro x k hk
        have l : k*x ∈ D ↔ x ∈ D := ⟨fun h => by simpa using D.mul_mem (D.inv_mem hk) h, D.mul_mem hk⟩
        have rr : x*k ∈ D ↔ x ∈ D := ⟨fun h => by simpa using D.mul_mem h (D.inv_mem hk), fun h => D.mul_mem h hk⟩
        simp [one,Set.indicator,l,rr]
      · refine (Set.finite_singleton (q D 1)).subset ?_
        intro a ha
        exact (qr a).symm.trans (QuotientGroup.eq.mpr (by simpa using D.inv_mem (nz _ ha)))
    have single {E : Type} [AddCommGroup E] [Module ℂ E] (F : M → E)
        (he : ∀ x y, q D x = q D y → F x = F y) : total D one F = F 1 := by
      rw [restrictSum ({1} : Finset M) id (by
        intro x hx y hy _
        exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) ho
        (by intro x hx; exact ⟨1,by simp,QuotientGroup.eq.mpr (by simpa using nz x hx)⟩) F he]
      simp [one,D.one_mem]
    have w1 := wb 1 1 U.one_mem
    simp [χ] at w1
    exact ⟨ho,by rw [single Y yq,single W wq,w1]; simp [Y]⟩
  have add : ∀ f ∈ C, ∀ g ∈ C, f+g ∈ C := by
    rintro f ⟨hf,ef⟩ g ⟨hg,eg⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x k hk; simp only [Pi.add_apply,(hf.1 x k hk).1,(hf.1 x k hk).2,(hg.1 x k hk).1,(hg.1 x k hk).2,and_self]
    · exact (hf.2.union hg.2).subset (Function.support_add _ _)
    · rw [addTotal hf hg,addTotal hf hg,ef,eg,add_smul]
  have scale : ∀ c : ℂ, ∀ f ∈ C, c • f ∈ C := by
    rintro c f ⟨hf,ef⟩
    refine ⟨⟨?_,hf.2.subset ?_⟩,?_⟩
    · intro x k hk; simp only [Pi.smul_apply,(hf.1 x k hk).1,(hf.1 x k hk).2,and_self]
    · intro a ha h; change f (Quotient.out a) = 0 at h; exact ha (by simp [h])
    · rw [scaleTotal hf,scaleTotal hf,ef,smul_assoc]
  have mult : ∀ f ∈ C, ∀ g ∈ C, conv f g ∈ C := by
    intro f hf g hg
    obtain ⟨h1,e1⟩ := (eig f).mp hf
    obtain ⟨h2,e2⟩ := (eig g).mp hg
    obtain ⟨h3,e3,e4⟩ := prod f g h1 h2
    apply (eig _).mpr
    refine ⟨h3,?_⟩
    rw [e4,e2,e3, mul_comm,mul_smul,← e1]
    change total D f (fun x => π x (val g • v)) = val g • total D f Y
    rw [basic (show bi D f from h1),basic (show bi D f from h1),Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul,smul_comm]
  intro f hf
  have e := ((eig f).mp (gen C (fun f h => (eig f).mpr (hs f h)) unit add scale mult f hf)).2
  refine ⟨(formula f hf).1,e,?_⟩
  intro T hi hc'
  rw [← e]
  exact (restrictSum T id (fun x hx y hy h => hi x hx y hy (QuotientGroup.eq.mp h)) (show bi D f from hf)
    (by intro x hx; obtain ⟨y,hy,he⟩ := hc' x hx; exact ⟨y,hy,QuotientGroup.eq.mpr he⟩) Y yq).symm
