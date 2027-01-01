import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Quadrature

namespace Packet.Cuspidal
open GlobalEis GlobalSeries AdelicHN Function
open scoped Classical ComplexConjugate
noncomputable section
variable {A F Z : Type} [CommRing A] [Field F] {m : ℕ} {φ : F →+* A}
  {K : Subgroup (Big m A)} {U : Bool → Submodule ℂ (Big m A → ℂ)}
  {h : Big m A → ℤ} {w : Big m A → ℂ} {tw : Family (Big m A)}
  {s : Scale h U} {D : Band φ K}

def visible (U : Bool → Submodule ℂ (Big m A → ℂ)) (g : Big m A) :=
  ∃ e f, f ∈ U e ∧ f g ≠ 0

lemma active (x : space h U) (g : Big m A) (hg : x.val g ≠ 0) : visible U g := by
  by_contra hv
  apply hg
  clear hg
  revert x
  apply induction
  · rfl
  · intro x y hx hy; rw [Submodule.coe_add,Pi.add_apply,hx,hy,zero_add]
  · intro c x hx; rw [Submodule.coe_smul_of_tower,Pi.smul_apply,hx,smul_zero]
  intro e f hf n
  have h0 : f g = 0 := by
    by_contra hn
    exact hv ⟨e,f,hf,hn⟩
  rw [p_val hf,strip,h0,ite_self]

lemma visible.shift {g : Big m A} (hg : visible U g) (s : Scale h U) (i : ℤ) :
    visible U (s.act i g) := by
  obtain ⟨e,f,hf,hn⟩ := hg
  refine ⟨e,f,hf,?_⟩
  rw [s.phase _ _ hf]
  exact mul_ne_zero (inv_ne_zero (zpow_ne_zero _ (s.ha e))) hn

lemma Level.height_rel (L : Level φ K h w U) {a b : Big m A} (e : related φ K a b) : h a = h b := by
  obtain ⟨p,hp,u,hu,k,hk,h⟩ := (rel_iff ..).mp e
  rw [← L.para _ hp,h,L.right k hk,L.rad u hu]

lemma Level.value_rel [Nontrivial A] (L : Level φ K h w U) (x : space h U) {a b : Big m A}
    (e : related φ K a b) : x.val a = x.val b := by
  apply invariant (L.height_rel e) _ x
  obtain ⟨p,hp,u,hu,k,hk,h⟩ := (rel_iff ..).mp e
  intro i f hf
  have sec := L.sec i f hf
  rw [← para_invariance sec p hp a,h,sec.right k hk,sec.invN u hu]

lemma Level.detect [Nontrivial A] (L : Level φ K h w U)
    (D : Band φ K) (x : space h U)
    (hz : ∀ g, D.inside g → x.val g = 0) : x = 0 := by
  apply Subtype.ext
  funext g
  obtain ⟨z,hi⟩ := D.all g
  obtain ⟨c,hc⟩ := L.phase z⁻¹
  have e := covariant (U := U) (L.scalar z⁻¹ (central (m+m) z*g))
    (fun i f hf => hc i f hf _) x
  rw [← mul_assoc,← central_mul,inv_mul_cancel,central_one,one_mul,hz _ hi,mul_zero] at e
  exact e

def Grid (D : Band φ K) (s : Scale h U) :=
  ∃ T : Finset (Big m A), ∀ g, visible U g → D.inside g → 0 ≤ h g → h g < s.d →
    ∃ t ∈ T, related φ K g t

structure Motion (D : Band φ K) (s : Scale h U) : Prop where
  inside : ∀ n g, D.inside g → D.inside (s.act n g)
  rel : ∀ n a b, related φ K a b → related φ K (s.act n a) (s.act n b)

lemma Grid.choices (C : Grid D s) (L : Level φ K h w U) :
    ∃ (Y : Type) (_ : Finite Y) (p : Y → Big m A),
      (∀ i, D.inside (p i) ∧ 0 ≤ h (p i) ∧ h (p i) < s.d) ∧
      (∀ i j, related φ K (p i) (p j) → i = j) ∧
      ∀ g, visible U g → D.inside g → 0 ≤ h g → h g < s.d → ∃ i, related φ K g (p i) := by
  obtain ⟨T,hT⟩ := C
  let W := {g : ↥T // D.inside g.val ∧ 0 ≤ h g.val ∧ h g.val < s.d}
  let R : Setoid W := {
    r := fun x y => related φ K x.val.val y.val.val
    iseqv := ⟨fun _ => rel_refl ..,fun e => rel_symm e,fun e f => rel_trans e f⟩ }
  refine ⟨Quotient R,inferInstance,fun i => i.out.val.val,fun i => i.out.property,?_,?_⟩
  · intro i j e
    exact (Quotient.out_eq i).symm.trans ((Quotient.sound (s := R) e).trans (Quotient.out_eq j))
  intro g hg hd h₀ h₁
  obtain ⟨t,ht,he⟩ := hT g hg hd h₀ h₁
  let a : W := ⟨⟨t,ht⟩,(D.equiv he).mp hd,(L.height_rel he) ▸ h₀,(L.height_rel he) ▸ h₁⟩
  let i := Quotient.mk R a
  exact ⟨i,rel_trans he (show related φ K a.val.val i.out.val.val from
    Quotient.exact (s := R) (Quotient.out_eq i).symm)⟩

set_option maxHeartbeats 1000000 in
theorem Grid.samples [Nontrivial A] (C : Grid D s) (M : Motion D s) (L : Level φ K h w U)
    (hp : proper φ K) (B : input φ K h w U tw)
    (inv : ∀ n g, mass φ K w (s.act n g) = mass φ K w g) :
    ∃ (Z : Type) (S : Samples s Z), Representatives D S w := by
  obtain ⟨Y,hy,p,valid,uniq,cov⟩ := C.choices L
  let Z := Y × ℤ
  let t : Z → Big m A := fun z => s.act z.2 (p z.1)
  have cover (g : Big m A) (hv : visible U g) (hi : D.inside g) : ∃ z, related φ K g (t z) := by
    let i := h g / (s.d : ℤ)
    have hd : (0:ℤ) < s.d := by exact_mod_cast s.hd
    have he : h (s.act i g) = h g % (s.d:ℤ) := by rw [s.height,Int.emod_def]
    obtain ⟨z,hz⟩ := cov _ (hv.shift s i) (M.inside _ _ hi)
      (he.symm ▸ Int.emod_nonneg _ hd.ne') (he.symm ▸ Int.emod_lt_of_pos _ hd)
    have h' := M.rel (-i) _ _ hz
    rw [s.plus,neg_add_cancel,s.zero] at h'
    exact ⟨(z,-i),h'⟩
  have det (x : space h U) (hz : ∀ i, x.val (t i) = 0) : x = 0 := by
    apply L.detect D x
    intro g hi
    by_contra hn
    obtain ⟨z,he⟩ := cover g (active _ _ hn) hi
    exact hn ((L.value_rel x he).trans (hz z))
  have fin (x : space h U) : HasFiniteSupport (fun z => x.val (t z)) := by
    apply (Set.finite_iUnion (fun y : Y => (finite_shifts s (p y) x).image (Prod.mk y))).subset
    rintro ⟨y,i⟩ hn
    exact Set.mem_iUnion.mpr ⟨y,i,hn,rfl⟩
  choose a ha ea using fun y => mass_pos hp B (p y)
  let S : Samples s Z := {
    pt := t
    wt := fun z => a z.1
    pos := fun z => ha _
    finite := fin
    detect := det
    perm := fun n => Equiv.prodCongr (Equiv.refl Y) (Equiv.addLeft n)
    equiv := fun n z => (s.plus n z.2 (p z.1)).symm
    same := fun _ _ => rfl }
  refine ⟨Z,S,fun z => M.inside _ _ (valid _).1,?_,fun x g hd hn => cover g (active x _ hn) hd,
    fun z => (ea z.1).trans (inv _ _).symm⟩
  rintro ⟨y,i⟩ ⟨b,j⟩ he
  have e : related φ K (s.act (i-j) (p y)) (p b) := by
    have e := M.rel (-j) (s.act i (p y)) (s.act j (p b)) he
    rw [s.plus,s.plus,neg_add_cancel,s.zero,neg_add_eq_sub] at e
    exact e
  have hh := L.height_rel e
  rw [s.height] at hh
  obtain ⟨_,hy₁,hy₂⟩ := valid y
  obtain ⟨_,hb₁,hb₂⟩ := valid b
  have hd : 0 ≤ (s.d:ℤ) := Int.natCast_nonneg _
  have hij : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · have := mul_le_mul_of_nonneg_left (show i-j ≤ -1 by omega) hd
      omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ i-j by omega) hd
      omega
  subst j
  rw [sub_self,s.zero] at e
  exact Prod.ext (uniq y b e) rfl

end
end Packet.Cuspidal