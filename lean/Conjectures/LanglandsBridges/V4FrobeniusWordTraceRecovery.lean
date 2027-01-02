import Mathlib
import Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev

namespace WordRecovery100
open Filter Topology
open scoped Classical
noncomputable section

abbrev Radius := {r : ℝ // 0 < r}

lemma small (s : Finset Radius) : ∃ r : Radius, ∀ a ∈ s, r.val ≤ a.val := by
  by_cases h : s.Nonempty
  · obtain ⟨r, _, hr⟩ := s.exists_min_image Subtype.val h
    exact ⟨r, hr⟩
  exact ⟨⟨1,one_pos⟩,fun a ha => (h ⟨a,ha⟩).elim⟩

lemma compact_all {X : Type} [TopologicalSpace X] {Y : Set X}
    (hY : IsCompact Y) (P : Radius → X → Prop)
    (cl : ∀ r, IsClosed {x | P r x})
    (ok : ∀ S : Finset Radius, ∃ x ∈ Y, ∀ r ∈ S, P r x) :
    ∃ x ∈ Y, ∀ r, P r x := by
  obtain ⟨x,hx,h⟩ := hY.inter_iInter_nonempty (fun r => {x | P r x}) cl (by
    intro s
    obtain ⟨x,hx,h⟩ := ok s
    exact ⟨x,hx,Set.mem_iInter₂.mpr h⟩)
  exact ⟨x,hx,Set.mem_iInter.mp h⟩

lemma closedForall {X A : Type} [TopologicalSpace X] {p : X → A → Prop}
    (h : ∀ a, IsClosed {x | p x a}) : IsClosed {x | ∀ a, p x a} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

lemma closedImp {X : Type} [TopologicalSpace X] {q : Prop} {p : X → Prop}
    (h : q → IsClosed {x | p x}) : IsClosed {x | q → p x} := by
  by_cases e : q
  · simpa [e] using h e
  simp [e]

variable {Γ T α k L : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Group T] [NormedField k] [TopologicalSpace L]

lemma sideOpen (D : Subgroup Γ) (h : IsOpen (D : Set Γ)) (g : Γ) :
    IsOpen {x : Γ | x * g⁻¹ ∈ D} :=
  h.preimage (continuous_id.mul continuous_const)

lemma nearTrans (D : Subgroup Γ) {a b c : Γ}
    (x : a * b⁻¹ ∈ D) (y : b * c⁻¹ ∈ D) : a * c⁻¹ ∈ D := by
  simpa [mul_assoc] using D.mul_mem x y

lemma nearSymm (D : Subgroup Γ) {a b : Γ} (x : a * b⁻¹ ∈ D) : b * a⁻¹ ∈ D := by
  simpa using D.inv_mem x

lemma pick {π : α → Γ} (dense : Dense (Set.range π))
    (D : Radius → Subgroup Γ) (op : ∀ r, IsOpen (D r : Set Γ))
    (τ : Γ →* T) (hτ : IsOpen (τ.ker : Set Γ)) (g : Γ) (s : Finset Radius) :
    ∃ i, τ (π i) = τ g ∧ ∀ r ∈ s, π i * g⁻¹ ∈ D r := by
  let U : Set Γ := {x | x * g⁻¹ ∈ τ.ker} ∩ ⋂ r ∈ s, {x | x * g⁻¹ ∈ D r}
  have hu : IsOpen U :=
    (sideOpen _ hτ g).inter (isOpen_biInter_finset fun r _ => sideOpen _ (op r) g)
  have hg : g ∈ U := ⟨by simp,Set.mem_iInter₂.mpr (by simp)⟩
  obtain ⟨_,⟨i,rfl⟩,h,h'⟩ := dense.exists_mem_open hu ⟨g,hg⟩
  exact ⟨i, by simpa [MonoidHom.mem_ker,mul_inv_eq_one] using h, fun r hr => Set.mem_iInter₂.mp h' r hr⟩


lemma recover {π : α → Γ} (dense : Dense (Set.range π))
    (z : α → k) (D : Radius → Subgroup Γ) (op : ∀ r, IsOpen (D r : Set Γ))
    (τ : Γ →* T) (hτ : IsOpen (τ.ker : Set Γ))
    (Y : Set L) (hY : IsCompact Y)
    (A : T → L → k) (hA : ∀ u, Continuous (A u))
    (test : ∀ (r : Radius) (i : α), ∃ x ∈ Y, ∀ j, π i * (π j)⁻¹ ∈ D r →
       dist (A (τ (π i)) x) (z j) ≤ r.val) :
    ∃ tr : Γ → k, Continuous tr ∧
      (∀ g r j, g * (π j)⁻¹ ∈ D r → dist (tr g) (z j) ≤ 3*r.val) ∧
      (∀ h, (∀ r, h ∈ D r) → ∀ g, tr (h*g) = tr g) := by
  have both (r : Radius) (i j : α) (h : π i * (π j)⁻¹ ∈ D r) :
      dist (z i) (z j) ≤ 2*r.val := by
    obtain ⟨x,_,hx⟩ := test r i
    have h₁ := hx i (by simp)
    have h₂ := hx j h
    exact (dist_triangle_left _ _ _).trans (by linarith)
  have aux (g : Γ) : ∃ w : k, ∀ r j, g * (π j)⁻¹ ∈ D r →
      dist w (z j) ≤ 3*r.val := by
    let P := fun (r : Radius) (x : L) => ∀ j, g * (π j)⁻¹ ∈ D r →
        dist (A (τ g) x) (z j) ≤ 3*r.val
    have closed (r : Radius) : IsClosed {x | P r x} := by
      unfold P
      refine closedForall (fun j => closedImp (fun _ => ?_))
      exact isClosed_le ((hA _).dist continuous_const) continuous_const
    obtain ⟨x,_,hx⟩ := compact_all hY P closed (by
      intro s
      obtain ⟨δ,hδ⟩ := small s
      obtain ⟨i,hi,hin⟩ := pick dense D op τ hτ g s
      obtain ⟨x,hx,hd⟩ := test δ i
      refine ⟨x,hx,?_⟩
      intro r hr j hj
      have hb := both r i j (nearTrans _ (hin r hr) hj)
      have h := hd i (by simp)
      rw [hi] at h
      exact (dist_triangle _ (z i) _).trans (by linarith [hδ r hr]))
    exact ⟨_, hx⟩
  choose tr ht using aux
  have close (r : Radius) (g g' : Γ) (h : g * g'⁻¹ ∈ D r) :
      dist (tr g) (tr g') ≤ 6*r.val := by
    obtain ⟨i,_,hi⟩ := pick dense D op τ hτ g' {r}
    have hm := nearSymm _ (hi r (by simp))
    have h₁ := ht g r i (nearTrans _ h hm)
    have h₂ := ht g' r i hm
    exact (dist_triangle_right _ _ _).trans (by linarith)
  refine ⟨tr,continuous_iff_continuousAt.mpr ?_,ht,?_⟩
  · intro g
    refine Metric.tendsto_nhds.mpr ?_
    intro ε he
    let r : Radius := ⟨ε/7,by positivity⟩
    filter_upwards [(sideOpen (D r) (op r) g).mem_nhds (show g * g⁻¹ ∈ D r by simp)] with y hy
    exact (close r y g hy).trans_lt (by dsimp [r];linarith)
  · intro h hh g
    by_contra hn
    have hp := dist_pos.mpr hn
    let r : Radius := ⟨dist (tr (h*g)) (tr g)/7, by positivity⟩
    have hc := close r (h*g) g (by simpa [mul_assoc] using hh r)
    dsimp [r] at hc
    linarith


lemma wordEq {m : ℕ} {y z : Fin m → Γ} (D : Subgroup Γ) [D.Normal]
    (h : ∀ i, z i * (y i)⁻¹ ∈ D) (w : List (Fin m)) :
    (w.map z).prod * (w.map y).prod⁻¹ ∈ D := by
  let p := QuotientGroup.mk' D
  have e : p ∘ z = p ∘ y := by
    funext i
    exact QuotientGroup.eq_iff_div_mem.mpr (by rw [div_eq_mul_inv]; exact h i)
  rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem]
  change p _ = p _
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map, e]

lemma exactTuple {m : ℕ} (Y : Set L) (hY : IsCompact Y)
    (P : (Fin m → L) → Prop) (hP : IsClosed {x | P x})
    (b : ℕ) (A : List (Fin m) → (Fin m → L) → k) (hA : ∀ w, Continuous (A w))
    (target : List (Fin m) → k)
    (ok : ∀ r : Radius, ∃ x : Fin m → L, (∀ i, x i ∈ Y) ∧ P x ∧
      ∀ w : List (Fin m), w.length ≤ b → dist (A w x) (target w) ≤ 4*r.val) :
    ∃ x, (∀ w : List (Fin m), w.length ≤ b → A w x = target w) ∧ P x := by
  let Q := fun (r : Radius) (x : Fin m → L) => P x ∧ ∀ w : List (Fin m),
      w.length ≤ b → dist (A w x) (target w) ≤ 4*r.val
  have h (r : Radius) : IsClosed {x | Q r x} := by
    refine hP.inter (show IsClosed {x | ∀ w : List (Fin m),
      w.length ≤ b → dist (A w x) (target w) ≤ 4*r.val} from ?_)
    refine closedForall (fun w => closedImp (fun _ => ?_))
    exact isClosed_le ((hA w).dist continuous_const) continuous_const
  have cy : IsCompact {x : Fin m → L | ∀ i, x i ∈ Y} := isCompact_pi_infinite fun _ => hY
  obtain ⟨x,_,hx⟩ := compact_all cy Q h (by
    intro s
    obtain ⟨δ,hδ⟩ := small s
    obtain ⟨x,hy,hp,hh⟩ := ok δ
    exact ⟨x,hy,fun r hr => ⟨hp,fun w hw => (hh w hw).trans (by linarith [hδ r hr])⟩⟩)
  refine ⟨x,?_,(hx ⟨1,one_pos⟩).1⟩
  intro w hw
  by_contra ne
  have hd := dist_pos.mpr ne
  have ht := (hx ⟨dist (A w x) (target w) / 5, by positivity⟩).2 w hw
  dsimp only at ht
  linarith

abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k

variable {n m : ℕ} {H : Subgroup (Mat k n)ˣ}

lemma trCont (z : Fin m → Mat k n) (w : List (Fin m)) :
    Continuous fun x : Fin m → H =>
      Matrix.trace ((w.map (fun i => (x i).val.val * z i)).prod) := by
  apply Continuous.matrix_trace
  induction w with
  | nil => exact continuous_const
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons]
    exact ((Units.continuous_val.comp (continuous_subtype_val.comp (continuous_apply i))).matrix_mul
      continuous_const).matrix_mul ih

lemma coordCont (b : Bool) (i j : Fin n) :
    Continuous fun x : H => if b then x.val.val i j else x.val.inv i j := by
  have h : Continuous fun x : H => x.val := continuous_subtype_val
  cases b
  · exact (Units.continuous_val.comp h.inv).matrix_elem i j
  · exact (Units.continuous_val.comp h).matrix_elem i j
open scoped Pointwise

lemma frobDense (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let q := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    ∀ (V : P → ValuationSubring B) (U : Set P),
    (∀ v, (V v).comap (algebraMap F B) = v.val) → Uᶜ.Finite →
    let fr := fun v : U => {g : Γ | ∃ a : (V v.val).decompositionSubgroup F,
        a.val = g ∧ ∀ x : V v.val,
          (V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
    Dense {g : Γ | ∃ v : U, ∃ s ∈ fr v, ∃ a : Γ, g = a * s * a⁻¹} := by
  intro B G P q V U hV hU fr
  obtain ⟨h,_,dense⟩ := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
  choose s hs using fun v => (h v).choose_spec.2.2.2.1 (V v) (hV v)
  refine (dense hU.toFinset 0 s (fun v => ⟨V v,hV v,hs v⟩)).mono ?_
  rintro g ⟨v,hv,_,a,_,rfl⟩
  have hv' : v ∈ U := by simpa using hv
  have hd : s v ∈ (V v).decompositionSubgroup F := by
    rw [← Subgroup.inv_mem_iff]
    apply MulAction.mem_stabilizer_iff.mpr
    apply ValuationSubring.ext
    intro x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,inv_inv]
    exact (hs v).1 x
  refine ⟨⟨v,hv'⟩,s v,⟨⟨s v,hd⟩,rfl,?_⟩,a,rfl⟩
  intro x
  have hx : (s v)⁻¹ x.val ∈ V v := by
    rw [← (hs v).1]
    simpa using x.property
  have he := (hs v).2 _ hx
  rw [show s v ((s v)⁻¹ x.val) = x.val from (s v).apply_symm_apply _] at he
  change (V v).valuation ((s v)⁻¹ x.val - x.val ^ q v) < 1
  rw [← neg_sub, Valuation.map_neg]
  exact he

end
end WordRecovery100
open WordRecovery100
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4FrobeniusWordTraceRecovery : (by
  classical
  exact
  ∀(p n:ℕ) [Fact p.Prime] (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] [NormedField k],
  let I:=Fin n
  let M:=Matrix I I k
  let Z:=Bool×I×I
  let B:=AlgebraicClosure F
  let Γ:=B ≃ₐ[F] B
  let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
  ∀(L:Subgroup Mˣ) (τ:Γ→* Equiv.Perm I) (V:P→ ValuationSubring B) (U:Set P) (t:U→L),
  IsOpen (τ.ker:Set Γ)→(∀v,(V v).comap (algebraMap F B)=v.val)→Uᶜ.Finite→
  let act:=fun (g:Γ) (a:M)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let cd:=fun (a:Mˣ) (i:Z)=>
  if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
  let inertia:=fun v:U=> {g:Γ | ∃a∈(V v.val).inertiaSubgroup F,a.val=g}
  let fr:=fun v:U=> {g:Γ | ∃a:(V v.val).decompositionSubgroup F,a.val=g∧
∀x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
  let pm:=fun g:Γ=> (Matrix.of fun i j=> if i=τ g j then 1 else 0:M)
  let X:=fun m:ℕ=> Fin m→ L
  let reg:=fun (m:ℕ) (y:Fin m→ Γ) (f:X m→ k)=>
  (∃p:MvPolynomial (Fin m × Z) k,∀x:X m,
  f x=MvPolynomial.eval (fun a=> cd (x a.1).val a.2) p)∧
∀(a:L) (x b:X m),
  (∀i,(b i).val.val=a.val.val * (x i).val.val * act (y i) a.val.inv)→ f b=f x
  (let test:=fun g:Γ=>∃v:U,∃s∈fr v,∃a:Γ,g=a*s*a⁻¹;
  ∃Y:Set L,IsCompact Y ∧ ∀ε:ℝ,0<ε→∃D:Subgroup Γ,D.Normal ∧ IsOpen (D:Set Γ) ∧
  (∀v:U,∀g∈inertia v,g∈D) ∧
  ∀m:ℕ,∀y:Fin m→Γ,(∀i,test (y i))→∃x:X m,
  (∀i,x i∈Y) ∧
  (∀w:List (Fin m),w.length≤n^2 + 2→∀v:U,∀s∈fr v,
    (∃a:Γ,(w.map y).prod * (a*s*a⁻¹)⁻¹∈D)→
    ‖Matrix.trace ((w.map (fun i=> (x i).val.val * pm (y i))).prod) -
      Matrix.trace ((t v).val.val * pm s)‖ ≤ ε) ∧
  ∀i v,y i∈fr v→∀f,reg 1 (fun _=>y i) f→f (fun _=>x i)=f (fun _=>t v))→
  ∃tr:Γ→k,Continuous tr ∧ (∀v,∀g∈inertia v,∀a:Γ,tr (g*a)=tr a) ∧
  ∀m:ℕ,∀y:Fin m→Γ,∃x:X m,
  (∀w:List (Fin m),w.length≤n^2 + 2→
  Matrix.trace ((w.map (fun i=> (x i).val.val * pm (y i))).prod)=tr ((w.map y).prod))∧
  ∀i v,y i∈fr v→∀f,reg 1 (fun _=>y i) f→f (fun _=>x i)=f (fun _=>t v)) := by
  classical
  intro p n hp F k iF iA iFF ik I M Z B Γ P q L τ V U t hτ hV hU act cd inertia fr pm X reg
  rintro ⟨Y,hY,h⟩
  choose D hn ho hi hx using fun r : Radius => h r.val r.property
  let J := Σ v : U, ↥(fr v) × Γ
  let π := fun j : J => j.2.2 * j.2.1.val * j.2.2⁻¹
  let test := fun g : Γ => ∃ v : U, ∃ s ∈ fr v, ∃ a : Γ, g = a*s*a⁻¹
  have dense : Dense (Set.range π) := by
    apply (frobDense p F V U hV hU).mono
    rintro g ⟨v,s,hs,a,rfl⟩
    exact ⟨⟨v,⟨s,hs⟩,a⟩,rfl⟩
  have ht (j : J) : test (π j) :=
    ⟨j.1,j.2.1.val,j.2.1.property,j.2.2,rfl⟩
  let z := fun j : J => Matrix.trace ((t j.1).val.val * pm j.2.1.val)
  let R := fun u : Equiv.Perm I => (Matrix.of fun i j => if i = u j then 1 else 0 : M)
  let A := fun (u : Equiv.Perm I) (x : L) => Matrix.trace (x.val.val * R u)
  have hc (u) : Continuous (A u) :=
    ((Units.continuous_val.comp (show Continuous (fun x : L => x.val) from
      continuous_subtype_val)).matrix_mul continuous_const).matrix_trace
  have htest (r : Radius) (i : J) : ∃ x ∈ Y, ∀ j, π i * (π j)⁻¹ ∈ D r →
      dist (A (τ (π i)) x) (z j) ≤ r.val := by
    obtain ⟨x,hy,hw,_⟩ := hx r 1 (fun _ => π i) (fun _ => ht i)
    refine ⟨x 0,hy 0,?_⟩
    intro j hj
    have he := hw [0] (by simp) j.1 j.2.1.val j.2.1.property
      ⟨j.2.2, by simpa [π] using hj⟩
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,dist_eq_norm] using he
  obtain ⟨tr,hcTr,hclose,hinv⟩ := recover dense z D ho τ hτ Y hY A hc htest
  refine ⟨tr,hcTr,fun v g hg => hinv g (fun r => hi r v g hg),?_⟩
  intro m y
  let goal := fun x : X m => ∀ i v, y i ∈ fr v → ∀ f,
    reg 1 (fun _ => y i) f → f (fun _ => x i) = f (fun _ => t v)
  have closed : IsClosed {x | goal x} := by
    unfold goal
    refine closedForall (fun i => closedForall (fun v => closedImp (fun _ =>
      closedForall (fun f => closedImp (fun hf => ?_)))))
    obtain ⟨a, ha⟩ := hf.1
    have cont : Continuous (fun x : X m => f (fun _ => x i)) := by
      simp only [ha]
      refine a.continuous_eval.comp (continuous_pi fun j => ?_)
      exact (coordCont (H := L) j.2.1 j.2.2.1 j.2.2.2).comp (continuous_apply i)
    exact isClosed_eq cont continuous_const
  let Btr := fun (w : List (Fin m)) (x : X m) =>
    Matrix.trace ((w.map (fun i => (x i).val.val * pm (y i))).prod)
  refine exactTuple Y hY goal closed (n^2+2) Btr
    (fun w => trCont (H := L) (fun i => pm (y i)) w)
    (fun w => tr ((w.map y).prod)) ?_
  intro r
  have hn' : (D r).Normal := hn r
  have rep (i : Fin m) : ∃ a : Γ, test a ∧ τ a = τ (y i) ∧ a * (y i)⁻¹ ∈ D r ∧
      (∀ v, y i ∈ fr v → a = y i) := by
    by_cases hh : test (y i)
    · exact ⟨_,hh,rfl,by simp,fun _ _ => rfl⟩
    obtain ⟨j,hj,hnj⟩ := pick dense D ho τ hτ (y i) {r}
    refine ⟨π j,ht j,hj,hnj r (by simp),?_⟩
    intro v hv
    exact (hh ⟨v,y i,hv,1,by simp⟩).elim
  choose a hta hτa hda hfa using rep
  obtain ⟨x,hy,hw,hreg⟩ := hx r m a hta
  refine ⟨x,hy,?_,?_⟩
  · intro i v hv f hf
    have eq := hfa i v hv
    have hri := hreg i v
    rw [eq] at hri
    exact hri hv f hf
  · intro w hlen
    let g := (w.map y).prod
    obtain ⟨j,_,hj⟩ := pick dense D ho τ hτ g {r}
    have hgj := nearSymm (D r) (hj r (by simp))
    have hdw := wordEq (D r) hda w
    have hwm := hw w hlen j.1 j.2.1.val j.2.1.property ⟨j.2.2,nearTrans _ hdw hgj⟩
    have hpma (i : Fin m) : pm (a i) = pm (y i) := by
      change R (τ (a i)) = R (τ (y i))
      rw [hτa]
    simp only [hpma] at hwm
    have hd : dist (Btr w x) (z j) ≤ r.val := by rw [dist_eq_norm];exact hwm
    have hc' := hclose g r j hgj
    exact (dist_triangle_right _ _ (z j)).trans (by linarith)
