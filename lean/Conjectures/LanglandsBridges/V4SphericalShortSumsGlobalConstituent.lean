import Mathlib

theorem short_inj {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (D : Module.End ℂ E) (Z : Submodule ℂ E) (h : ∀ x ∈ Z, D x ∈ Z)
    (w : E) (hw : w ∉ Z) (hd : D w ∈ Z) : ¬ Function.Injective D := by
  intro hi
  let d : Module.End ℂ Z := D.restrict h
  have inj : Function.Injective d := fun x y e => Subtype.ext (hi (congrArg Subtype.val e))
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp inj) (⟨D w,hd⟩ : Z)
  have e : x.val = w := hi (congrArg Subtype.val hx)
  exact hw (e ▸ x.property)

theorem rs_avoid {I : Type} (S : Finset (I → ℂ)) (hn : ∀ x ∈ S, x ≠ 0) :
    ∃ m : ℕ, m ≤ S.card ∧ ∃ a : Fin m → I, ∀ x ∈ S, ∑ j, x (a j) ≠ 0 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨y,hy⟩ := hs
      obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
        by_contra! h
        exact hn y hy (funext h)
      let A := S.filter fun x => x i = 0
      let B := S.filter fun x => x i ≠ 0
      have hA : A ⊂ S := by
        refine ⟨Finset.filter_subset _ _,fun h => hi ?_⟩
        exact (Finset.mem_filter.mp (h hy)).2
      obtain ⟨m,hm,a,ha⟩ := ih A hA (fun x hx => hn x (hA.1 hx))
      let b := fun x : I → ℂ => -(∑ j, x (a j)) / x i
      obtain ⟨k,hk,hk'⟩ : ∃ k ∈ Finset.range (B.card + 1), (k : ℂ) ∉ B.image b := by
        by_contra! h
        have hsub : (Finset.range (B.card + 1)).image (fun k : ℕ => (k : ℂ)) ⊆ B.image b := by
          intro z hz
          obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
          exact h k hk
        have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range] at hc
        omega
      have hh : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not (fun x : I → ℂ => x i = 0)
      rw [Finset.mem_range] at hk
      refine ⟨m+k,by omega,Fin.append a (fun _ : Fin k => i),?_⟩
      intro x hx
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left,Fin.append_right,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      by_cases h : x i = 0
      · simpa only [h,mul_zero,add_zero] using ha x (Finset.mem_filter.mpr ⟨hx,h⟩)
      · intro he
        apply hk'
        refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩,?_⟩
        apply (div_eq_iff h).mpr
        linear_combination -he

    · exact ⟨0,Nat.zero_le _,Fin.elim0,fun x hx => (hs ⟨x,hx⟩).elim⟩

theorem rs_li {V I : Type} [AddCommGroup V] [Module ℂ V] (D : I → Module.End ℂ V)
    (E : Set (I → ℂ)) (v : E → V) (hn : ∀ x, v x ≠ 0)
    (he : ∀ x : E, ∀ i, D i (v x) = x.val i • v x) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    intro f h
    have hf : ∀ y ∈ s, f y = 0 := by
      intro y hy
      have hne : y.val ≠ x.val := fun e => hx ((Subtype.ext e : y = x) ▸ hy)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      have h1 : ∑ z ∈ insert x s, ((z.val i - x.val i) * f z) • v z = 0 := by
        calc
          _ = D i (∑ z ∈ insert x s, f z • v z) - x.val i • ∑ z ∈ insert x s, f z • v z := by
            rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro z _
            rw [map_smul, he, sub_mul, sub_smul, mul_smul, mul_smul, smul_comm (f z)]
          _ = 0 := by rw [h, map_zero, smul_zero, sub_zero]
      rw [Finset.sum_insert hx, sub_self, zero_mul, zero_smul, zero_add] at h1
      exact (mul_eq_zero.mp (ih (fun z => (z.val i - x.val i) * f z) h1 y hy)).resolve_left (sub_ne_zero.mpr hi)
    rw [Finset.sum_insert hx, Finset.sum_eq_zero (fun z hz => by rw [hf z hz, zero_smul]), add_zero] at h
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (smul_eq_zero.mp h).resolve_right (hn _)
    · exact hf y hy

theorem rs_joint {V I : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (D : I → Module.End ℂ V) (comm : ∀ i j, Function.Commute (D i) (D j))
    (H : ∀ m : ℕ, m ≤ Module.finrank ℂ V → ∀ a : Fin m → I, ¬ Function.Injective (∑ j, D (a j) : Module.End ℂ V))
    (avoid : ∀ S : Finset (I → ℂ), (∀ x ∈ S, x ≠ 0) → ∃ m : ℕ, m ≤ S.card ∧ ∃ a : Fin m → I, ∀ x ∈ S, ∑ j, x (a j) ≠ 0)
    (ev : ∀ m : ℕ, ∀ a : Fin m → I, ¬ Function.Injective (∑ j, D (a j) : Module.End ℂ V) → ∃ (w : V) (l : I → ℂ), w ≠ 0 ∧ (∀ i, D i w = l i • w) ∧ ∑ j, l (a j) = 0) :
    ∃ w : V, w ≠ 0 ∧ ∀ i, D i w = 0 := by
  classical
  let E : Set (I → ℂ) := {l | ∃ w : V, w ≠ 0 ∧ ∀ i, D i w = l i • w}
  have hv : ∀ x : E, ∃ w : V, w ≠ 0 ∧ ∀ i, D i w = x.val i • w := fun x => x.property
  choose v hn he using hv
  have hl := rs_li D E v hn he
  letI : Finite E := hl.finite
  letI : Fintype E := Fintype.ofFinite E
  let S := Finset.univ.image (fun x : E => x.val)
  have hS : S.card ≤ Module.finrank ℂ V := Finset.card_image_le.trans
    ((Finset.card_univ : (Finset.univ : Finset E).card = Fintype.card E).le.trans hl.fintype_card_le_finrank)
  by_contra! hh
  have hz : ∀ x ∈ S, x ≠ 0 := by
    intro x hx h0
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, hi⟩ := hh (v z) (hn z)
    exact hi (by rw [he, h0, Pi.zero_apply, zero_smul])
  obtain ⟨m, hm, a, ha⟩ := avoid S hz
  obtain ⟨w, l, hw, hwl, hs⟩ := ev m a (H m (hm.trans hS) a)
  exact ha l (Finset.mem_image.mpr ⟨⟨l, w, hw, hwl⟩, Finset.mem_univ _, rfl⟩) hs

theorem sl_max (A : Type) [Group A] (w : A → ℂ) (hw : w ≠ 0) :
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let stable := fun Y : Submodule ℂ (A → ℂ) => ∀ f∈Y, ∀ a, tr a f∈Y
    ∃ N : Submodule ℂ (A → ℂ), N ≤ span w ∧ w∉N ∧ stable N ∧
      ∀ g ∈ span w, g∉N → span g ⊔ N = span w := by
  classical
  intro tr span stable
  have self (f : A → ℂ) : f ∈ span f := by
    apply Submodule.subset_span
    exact ⟨1, by funext x; simp [tr]⟩
  have stab (f : A → ℂ) : stable (span f) := by
    intro v hv a
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, rfl⟩ := hv
      apply Submodule.subset_span
      exact ⟨a*b, by funext x; simp [tr, mul_assoc]⟩
    | zero => exact (span f).zero_mem
    | add u v _ _ hu hv => exact (span f).add_mem hu hv
    | smul r u _ hu => exact (span f).smul_mem r hu
  have small (Y : Submodule ℂ (A → ℂ)) (hY : stable Y) (f : A → ℂ) (hf : f ∈ Y) :
      span f ≤ Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact hY f hf a
  let S := {Y : Submodule ℂ (A → ℂ) | Y ≤ span w ∧ w ∉ Y ∧ stable Y}
  have h0 : (⊥ : Submodule ℂ (A → ℂ)) ∈ S := by
    refine ⟨bot_le, by simpa using hw, ?_⟩
    intro f hf a
    rw [Submodule.mem_bot] at hf
    subst f
    exact (⊥ : Submodule ℂ (A → ℂ)).zero_mem
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ ub ∈ S, ∀ a ∈ c, a ≤ ub := by
    intro c hc hcc hne
    refine ⟨sSup c, ⟨sSup_le (fun a ha => (hc ha).1), ?_, ?_⟩, fun _ => le_sSup⟩
    · intro hw'
      obtain ⟨Y,hY,hy⟩ := (Submodule.mem_sSup_of_directed hne hcc.directedOn).mp hw'
      exact (hc hY).2.1 hy
    · intro f hf a
      obtain ⟨Y,hY,hy⟩ := (Submodule.mem_sSup_of_directed hne hcc.directedOn).mp hf
      exact (show Y ≤ sSup c from le_sSup hY) ((hc hY).2.2 f hy a)
  obtain ⟨N, _, hN⟩ := zorn_le_nonempty₀ S (fun c hc cc y hy => hchain c hc cc ⟨y,hy⟩) ⊥ h0
  obtain ⟨hle, hnot, hs⟩ := hN.prop
  refine ⟨N, hle, hnot, hs, ?_⟩
  intro g hg hn
  have hs' : stable (span g ⊔ N) := by
    intro v hv a
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    exact Submodule.mem_sup.mpr ⟨_, stab g x hx a, _, hs y hy a, rfl⟩
  have hle' := sup_le (small _ (stab w) g hg) hle
  refine le_antisymm hle' (small _ hs' w ?_)
  by_contra h
  exact hn (hN.le_of_ge (show span g ⊔ N ∈ S from ⟨hle', h, hs'⟩) le_sup_right
    (Submodule.mem_sup_left (self g)))


theorem forms_back : ∀ (A I B : Type) [Group A] [TopologicalSpace A]
      (rat good : A → Prop) (rad : B → A → Prop) (elliptic : Prop)
      (X V : Submodule ℂ (A → ℂ)) [FiniteDimensional ℂ V]
      (R : I → Finset A) (c : I → ℂ),
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let stable := fun Y : Submodule ℂ (A → ℂ) => ∀ f∈Y, ∀ a, tr a f∈Y
    let adm := fun Y : Submodule ℂ (A → ℂ) =>
      ∀ J : Subgroup A, IsOpen (J : Set A) → ∃ L : Submodule ℂ (A → ℂ),
        FiniteDimensional ℂ L ∧ ∀ f∈Y, (∀ j∈J, tr j f=f) → f∈L
    let cusp := fun f : A → ℂ => ∀ b : B, ∀ x : A, ∃ S : Finset A,
      S.Nonempty ∧ (∀ y∈S, rad b y) ∧ ∀ z, rad b z → (∑ y∈S, f (y*z*x))=0
    let T := fun i (f : A → ℂ) => ∑ a∈R i, tr a f
    V ≤ X → stable X → adm X →
    (∀ f∈X, (∀ b, rat b → ∀ x, f (b*x)=f x) ∧ IsLocallyConstant (fun a => tr a f)) →
    (∀ f∈V, ∀ a, good a → tr a f=f) →
    (∀ i, ∀ f∈V, T i f∈V ∧ ∀ j, T i (T j f)=T j (T i f)) →
    (elliptic →
      (∀ f∈X, cusp f) ∧
      ∀ Y : Submodule ℂ (A → ℂ), Y ≤ X → stable Y →
        ∃ Z : Submodule ℂ (A → ℂ), stable Z ∧ Disjoint Y Z ∧ Y ⊔ Z = X) →
    (∃ w ∈ V, w ≠ 0 ∧ ∀ i, T i w = c i • w) →
    ∃ (w f : A → ℂ) (N : Submodule ℂ (A → ℂ)),
      w∈V ∧ w ≠ 0 ∧ (∀ i, T i w = c i • w) ∧
      f∈span w ∧ span f ≤ X ∧ N ≤ span f ∧ f∉N ∧ stable N ∧
      (∀ b, rat b → ∀ x, f (b*x)=f x) ∧
      (∀ a, good a → tr a f=f) ∧
      (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧ (g∉N → span g ⊔ N=span f)) ∧
      adm (span f) ∧ (elliptic → N=⊥ ∧ ∀ g∈span f, cusp g) ∧
      (∀ i, T i f = c i • f) ∧
      ∀ (m : ℕ) (b : Fin m → A) (z : Fin m → ℂ),
        (∑ j, z j • tr (b j) w)=0 → (∑ j, z j • tr (b j) f)=0 := by
  classical
  intro A I B _ _ rat good rad elliptic X V _ R c tr span stable adm cusp T hv hx had hr hg ht hel he
  obtain ⟨w,hw,hw0,hew⟩ := he
  obtain ⟨N,hN,hwn,hst,hmax⟩ := sl_max A w hw0
  have self (f : A → ℂ) : f ∈ span f := by
    apply Submodule.subset_span
    exact ⟨1, by ext x; simp [tr]⟩
  have minimal (f : A → ℂ) (Y : Submodule ℂ (A → ℂ)) (s : stable Y) (h : f ∈ Y) : span f ≤ Y :=
    Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact s f h a)
  have closed (f : A → ℂ) : stable (span f) := by
    intro g h a
    induction h using Submodule.span_induction with
    | mem g h =>
      obtain ⟨b,rfl⟩ := h
      exact Submodule.subset_span (Set.mem_range.mpr ⟨a*b, by ext; simp [tr,mul_assoc]⟩)
    | zero => exact (span f).zero_mem
    | add x y _ _ h k => exact (span f).add_mem h k
    | smul c g _ h => exact (span f).smul_mem c h
  have sw := minimal w X hx (hv hw)
  have adm' (f : A → ℂ) (h : span f ≤ X) : adm (span f) := by
    intro J ho
    obtain ⟨L,hd,hl⟩ := had J ho
    exact ⟨L,hd,fun g h' => hl g (h h')⟩
  by_cases e : elliptic
  · obtain ⟨hc,hcomp⟩ := hel e
    obtain ⟨Z,hz,hd,hs⟩ := hcomp N (hN.trans sw) hst
    obtain ⟨n,hn,f,hf,heq⟩ := Submodule.mem_sup.mp (show w ∈ N ⊔ Z from hs.symm ▸ hv hw)
    have sf : f ∈ span w := by
      have h : n + f ∈ span w := heq.symm ▸ self w
      simpa using (span w).sub_mem h (hN hn)
    have fn : f ∉ N := fun h => hwn (heq ▸ N.add_mem hn h)
    have f0 : f ≠ 0 := fun h => fn (h.symm ▸ N.zero_mem)
    have fw := minimal f (span w) (closed w) sf
    have fx := fw.trans sw
    have fz := minimal f Z hz hf
    have unique (x : A → ℂ) (h : x ∈ N) (k : x ∈ Z) : x = 0 :=
      (Submodule.disjoint_def.mp hd) x h k
    have same (x y z : A → ℂ) (h : x ∈ Z) (k : y ∈ Z) (l : z ∈ N) (eq : x + z = y) : x = y := by
      have h' : z = y - x := by rw [← eq]; abel
      have hz' : z ∈ Z := h'.symm ▸ Z.sub_mem k h
      rwa [unique z l hz',add_zero] at eq
    have irred (g : A → ℂ) (h : g ∈ span f) (k : g ∉ (⊥ : Submodule ℂ (A → ℂ))) :
        span g ⊔ ⊥ = span f := by
      rw [sup_bot_eq]
      have gn : g ∉ N := fun l => k ((unique g l (fz h)))
      have gf := minimal g (span f) (closed f) h
      refine le_antisymm gf (minimal f _ (closed g) ?_)
      obtain ⟨x,hx',y,hy,eq⟩ := Submodule.mem_sup.mp (show f ∈ span g ⊔ N from
        (hmax g (fw h) gn).symm ▸ sf)
      exact same x f y (fz (gf hx')) hf hy eq ▸ hx'
    have eig (i : I) : T i f = c i • f := by
      have add : T i (n + f) = T i n + T i f := by
        simp only [T,show ∀ a, tr a (n+f) = tr a n + tr a f from fun _ => rfl,Finset.sum_add_distrib]
      have ew := hew i
      rw [← heq,add,smul_add] at ew
      apply same _ _ (T i n - c i • n)
      · exact Z.sum_mem fun a _ => hz f hf a
      · exact Z.smul_mem _ hf
      · exact N.sub_mem (N.sum_mem fun a _ => hst n hn a) (N.smul_mem _ hn)
      · rw [← add_sub_assoc,add_comm,ew]; abel
    refine ⟨w,f,⊥,hw,hw0,hew,sf,fx,bot_le,fun h => f0 h,?_,
      (hr f (sw sf)).1,?_,fun g h => ⟨(hr g (fx h)).2,irred g h⟩,adm' f fx,
      fun _ => ⟨rfl,fun g h => hc g (fx h)⟩,eig,?_⟩
    · intro g h a
      rw [show g = 0 from h]
      exact rfl
    · intro a ha
      have ew := hg w hw a ha
      rw [← heq,show tr a (n+f) = tr a n + tr a f from rfl] at ew
      apply same _ _ (tr a n - n) (hz f hf a) hf (N.sub_mem (hst n hn a) hn)
      rw [← add_sub_assoc,add_comm,ew]; abel
    · intro m b z h
      rw [← heq] at h
      simp only [show ∀ a, tr a (n+f) = tr a n + tr a f from fun _ => rfl,
        smul_add,Finset.sum_add_distrib] at h
      apply unique
      · rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)]
        exact N.neg_mem (N.sum_mem fun j _ => N.smul_mem _ (hst n hn _))
      · exact Z.sum_mem fun j _ => Z.smul_mem _ (hz f hf _)
  · exact ⟨w,w,N,hw,hw0,hew,self w,sw,hN,hwn,hst,(hr w (hv hw)).1,hg w hw,
      fun g h => ⟨(hr g (sw h)).2,hmax g h⟩,adm' w sw,fun h => (e h).elim,hew,fun _ _ _ h => h⟩

theorem shortEigen {V I : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (D : I → Module.End ℂ V) (comm : ∀ i j, Function.Commute (D i) (D j))
    (m : ℕ) (a : Fin m → I) (h : ¬ Function.Injective (⇑(∑ j, D (a j)))) :
    ∃ (w : V) (f : I → ℂ), w ≠ 0 ∧ (∀ i, D i w = f i • w) ∧ ∑ j, f (a j) = 0 := by
  classical
  let S : Module.End ℂ V := ∑ j, D (a j)
  let P := fun n : ℕ => ∃ K : Submodule ℂ V, K ≤ LinearMap.ker S ∧ K ≠ ⊥ ∧
    (∀ i, ∀ x ∈ K, D i x ∈ K) ∧ Module.finrank ℂ K = n
  have ex : ∃ n, P n := by
    refine ⟨_, LinearMap.ker S, le_rfl, mt LinearMap.ker_eq_bot.mp h, ?_, rfl⟩
    intro i x hx
    rw [LinearMap.mem_ker] at hx ⊢
    calc
      S (D i x) = D i (S x) := by
        simp only [S, LinearMap.sum_apply, map_sum]
        exact Finset.sum_congr rfl fun j _ => comm (a j) i x
      _ = 0 := by rw [hx, map_zero]
  obtain ⟨K, hK, hn, hs, hd⟩ := Nat.find_spec ex
  haveI : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hn
  have every : ∀ i, ∃ b : ℂ, ∀ x ∈ K, D i x = b • x := by
    intro i
    let T : Module.End ℂ K := (D i).restrict (hs i)
    obtain ⟨b, hb⟩ := T.exists_eigenvalue
    obtain ⟨x, hx⟩ := hb.exists_hasEigenvector
    have hxe : D i x.val = b • x.val := congrArg Subtype.val hx.apply_eq_smul
    let L := K ⊓ Module.End.eigenspace (D i) b
    have hl : L ≤ K := inf_le_left
    have hL : P (Module.finrank ℂ L) := by
      refine ⟨L, hl.trans hK, ?_, ?_, rfl⟩
      · have hxl : x.val ∈ L := ⟨x.property, Module.End.mem_eigenspace_iff.mpr hxe⟩
        intro ho
        rw [ho, Submodule.mem_bot] at hxl
        exact hx.2 (Subtype.ext hxl)
      · intro j y hy
        refine ⟨hs j y hy.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
        rw [comm i j y, Module.End.mem_eigenspace_iff.mp hy.2, map_smul]
    have he : L = K := Submodule.eq_of_le_of_finrank_le hl (hd ▸ Nat.find_min' ex hL)
    refine ⟨b, fun y hy => Module.End.mem_eigenspace_iff.mp ?_⟩
    exact (show y ∈ L from he.symm ▸ hy).2
  choose f hf using every
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨w, f, hw0, fun i => hf i w hw, ?_⟩
  have hwS := LinearMap.mem_ker.mp (hK hw)
  simp only [S, LinearMap.sum_apply, fun i => hf i w hw, ← Finset.sum_smul] at hwS
  exact (smul_eq_zero.mp hwS).resolve_right hw0

theorem Conjectures.LanglandsBridges.V4SphericalShortSumsGlobalConstituent : (by
  classical
  exact
    ∀ (A I B : Type) [Group A] [TopologicalSpace A]
      (rat good : A → Prop) (rad : B → A → Prop) (elliptic : Prop)
      (X V : Submodule ℂ (A → ℂ)) [FiniteDimensional ℂ V]
      (R : I → Finset A) (c : I → ℂ),
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let stable := fun Y : Submodule ℂ (A → ℂ) => ∀ f∈Y, ∀ a, tr a f∈Y
    let adm := fun Y : Submodule ℂ (A → ℂ) =>
      ∀ J : Subgroup A, IsOpen (J : Set A) → ∃ L : Submodule ℂ (A → ℂ),
        FiniteDimensional ℂ L ∧ ∀ f∈Y, (∀ j∈J, tr j f=f) → f∈L
    let cusp := fun f : A → ℂ => ∀ b : B, ∀ x : A, ∃ S : Finset A,
      S.Nonempty ∧ (∀ y∈S, rad b y) ∧ ∀ z, rad b z → (∑ y∈S, f (y*z*x))=0
    let T := fun i (f : A → ℂ) => ∑ a∈R i, tr a f
    V ≤ X → stable X → adm X →
    (∀ f∈X, (∀ b, rat b → ∀ x, f (b*x)=f x) ∧ IsLocallyConstant (fun a => tr a f)) →
    (∀ f∈V, ∀ a, good a → tr a f=f) →
    (∀ i, ∀ f∈V, T i f∈V ∧ ∀ j, T i (T j f)=T j (T i f)) →
    (elliptic →
      (∀ f∈X, cusp f) ∧
      ∀ Y : Submodule ℂ (A → ℂ), Y ≤ X → stable Y →
        ∃ Z : Submodule ℂ (A → ℂ), stable Z ∧ Disjoint Y Z ∧ Y ⊔ Z = X) →
    (∀ m : ℕ, m ≤ Module.finrank ℂ V → ∀ a : Fin m → I,
      ∃ (w : A → ℂ) (Z : Submodule ℂ (A → ℂ)), w∈V ∧ Z ≤ X ∧ stable Z ∧ w∉Z ∧
        (∑ j, (T (a j) w - c (a j) • w))∈Z) →
    ∃ (w f : A → ℂ) (N : Submodule ℂ (A → ℂ)),
      w∈V ∧ w ≠ 0 ∧ (∀ i, T i w = c i • w) ∧
      f∈span w ∧ span f ≤ X ∧ N ≤ span f ∧ f∉N ∧ stable N ∧
      (∀ b, rat b → ∀ x, f (b*x)=f x) ∧
      (∀ a, good a → tr a f=f) ∧
      (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧ (g∉N → span g ⊔ N=span f)) ∧
      adm (span f) ∧ (elliptic → N=⊥ ∧ ∀ g∈span f, cusp g) ∧
      (∀ i, T i f = c i • f) ∧
      ∀ (m : ℕ) (b : Fin m → A) (z : Fin m → ℂ),
        (∑ j, z j • tr (b j) w)=0 → (∑ j, z j • tr (b j) f)=0) := by
  classical
  intro A I B _ _ rat good rad elliptic X V _ R c tr span stable adm cusp T hVX hs ha hx hg ht he hw
  let U : I → Module.End ℂ V := fun i =>
    { toFun := fun v => ⟨T i v, (ht i v v.property).1⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change T i (x.val + y.val) = T i x.val + T i y.val
        ext a
        simp [T,tr,Finset.sum_apply,Finset.sum_add_distrib]
      map_smul' := by
        intro z x
        apply Subtype.ext
        change T i (z • x.val) = z • T i x.val
        ext a
        simp [T,tr,Finset.sum_apply,Finset.mul_sum] }
  let D := fun i => U i - c i • (1 : Module.End ℂ V)
  have e (i : I) (x : V) : D i x = U i x - c i • x := rfl
  have comm (i j : I) : Function.Commute (D i) (D j) := by
    intro x
    have h : U i (U j x) = U j (U i x) := Subtype.ext ((ht i x x.property).2 j)
    simp only [e,map_sub,map_smul,smul_sub]
    rw [h,smul_comm (c i) (c j)]
    abel
  have kernel (m : ℕ) (hm : m ≤ Module.finrank ℂ V) (a : Fin m → I) :
      ¬ Function.Injective (∑ j, D (a j) : Module.End ℂ V) := by
    obtain ⟨w,Z,hv,_,hz,hn,hwz⟩ := hw m hm a
    have ev (x : V) : ((∑ j, D (a j)) x).val =
        ∑ j, (T (a j) x.val - c (a j) • x.val) := by
      rw [LinearMap.sum_apply,Submodule.coe_sum]
      rfl
    apply short_inj (∑ j, D (a j)) (Z.comap V.subtype) _ (⟨w,hv⟩ : V) hn
    · change ((∑ j, D (a j)) (⟨w,hv⟩ : V)).val ∈ Z
      rw [ev]
      exact hwz
    · intro x hxz
      change x.val ∈ Z at hxz
      change ((∑ j, D (a j)) x).val ∈ Z
      rw [ev]
      exact Z.sum_mem fun j _ => Z.sub_mem (Z.sum_mem fun b _ => hz _ hxz b) (Z.smul_mem _ hxz)
  obtain ⟨w,hn,h⟩ := rs_joint D comm kernel rs_avoid (shortEigen D comm)
  apply forms_back A I B rat good rad elliptic X V R c hVX hs ha hx hg ht he
  refine ⟨w,w.property,fun eq => hn (Subtype.ext eq),fun i => ?_⟩
  exact congrArg Subtype.val (sub_eq_zero.mp ((e i w).symm.trans (h i)))
