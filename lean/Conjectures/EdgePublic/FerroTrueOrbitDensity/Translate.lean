import Conjectures.EdgePublic.FerroTrueOrbitDensity.PathAPI

noncomputable section
namespace FTOD.Patch
open Axis Pack Finset Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {D E : Finset (X l)} {g : ℝ} {W : M l}

def sendEdge (x : X l) (e : Bonds l) : Bonds l := (e.1 + x,e.2)

theorem tip_send (x : X l) (e : Bonds l) : FSM.tip (sendEdge x e) = FSM.tip e + x := by
  funext i
  simp only [FSM.tip,sendEdge,Pi.add_apply]
  exact add_right_comm _ _ _

theorem slide_iff (x u : X l) : u ∈ slide D x ↔ u-x ∈ D := by
  simp only [slide,mem_map,Equiv.coe_toEmbedding,Equiv.coe_addRight]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [add_sub_cancel_right]
  · exact fun h => ⟨_,h,sub_add_cancel _ _⟩

theorem slide_add (x : X l) {u : X l} (hu : u ∈ D) : u+x ∈ slide D x :=
  mem_map.mpr ⟨u,hu,rfl⟩

theorem touch_unsend (x : X l) (e : Bonds l) (h : e ∈ touch (slide D x)) :
    sendEdge (-x) e ∈ touch D := by
  rw [touch_iff,tip_send]
  simpa only [touch_iff,slide_iff,sendEdge,sub_eq_add_neg] using h

theorem slide_grow (D : Finset (X l)) (x : X l) :
    grow (slide D x) ⊆ slide (grow D) x := by
  intro z hz
  rw [slide_iff]
  rcases mem_union.mp hz with hh|hh
  · rcases mem_union.mp hh with h|h
    · exact inside_grow _ ((slide_iff _ _).mp h)
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      rw [sub_eq_add_neg]
      exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨_,touch_unsend x e he,rfl⟩))
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hh
    rw [sub_eq_add_neg]
    exact mem_union_right _ (mem_image.mpr ⟨_,touch_unsend x e he,tip_send _ _⟩)

theorem slide_halo (D : Finset (X l)) (x : X l) (N : ℕ) :
    halo (slide D x) N ⊆ slide (halo D N) x := by
  induction N with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [halo_succ,halo_succ]
    exact (grow_mono ih).trans (slide_grow _ _)

def moveUnit (x : X l) : (M l)ˣ where
  val := FSM.T (Equiv.addRight x)
  inv := FSM.T (Equiv.addRight x)⁻¹
  val_inv := by
    rw [FSM.T_mul,mul_inv_cancel]
    ext u v
    simp [FSM.T,Matrix.one_apply,eq_comm]
  inv_val := by
    rw [FSM.T_mul,inv_mul_cancel]
    ext u v
    simp [FSM.T,Matrix.one_apply,eq_comm]

def transport (x : X l) (Y : M l) := (moveUnit x).val * Y * (moveUnit x).inv

theorem transport_trans (x y z : X l) :
    transport x (trans y z) = trans (y+x) (z+x) := by
  change FSM.T (Equiv.addRight x) * FSM.T (Equiv.swap y z) * FSM.T (Equiv.addRight x)⁻¹ = _
  rw [FSM.T_mul,FSM.T_mul,← Equiv.swap_apply_apply]
  rfl

theorem transport_edge (x : X l) (e : Bonds l) :
    transport x (edge e) = edge (sendEdge x e) := by
  change transport x (trans e.1 (FSM.tip e)) = trans (e.1+x) (FSM.tip (sendEdge x e))
  rw [transport_trans,tip_send]

theorem transport_smul (x : X l) (t : ℝ) (Y : M l) :
    transport x (t • Y) = t • transport x Y := by
  rw [transport,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem transport_sum (x : X l) (Y Z : M l) :
    transport x (Y + Z) = transport x Y + transport x Z := by
  simp only [transport,mul_add,add_mul]

theorem transport_product (x : X l) (Y Z : M l) :
    transport x (Y * Z) = transport x Y * transport x Z := by
  simp only [transport,mul_assoc]
  rw [← mul_assoc (moveUnit x).inv (moveUnit x).val,(moveUnit x).inv_val,one_mul]

theorem transport_one (x : X l) : transport x 1 = 1 := by
  rw [transport,mul_one,(moveUnit x).val_inv]

theorem transport_exp (x : X l) (Y : M l) :
    transport x (exp Y) = exp (transport x Y) :=
  (Matrix.exp_units_conj (moveUnit x) Y).symm

theorem transport_ham (x : X l) (β : ℝ) :
    transport x (ham (β/2) univ) = ham (β/2) univ := by
  have h : Commute (moveUnit x).val (ham (β/2) univ) := spin_shift β x
  rw [transport,h.eq,mul_assoc,(moveUnit x).val_inv,mul_one]

theorem Kick.shift (h : Kick g D W) (x : X l) : Kick g (slide D x) (transport x W) := by
  obtain ⟨A,B,hA,hB,rfl⟩ := h
  refine ⟨_,_,?_,?_,transport_sum x A B⟩
  · rcases hA with rfl|⟨e,he,a,ha,hg,rfl⟩
    · exact .inl (by simp [transport])
    obtain ⟨h₁,h₂⟩ := (internal_iff e).mp he
    exact .inr ⟨sendEdge x e,(internal_iff _).mpr ⟨slide_add x h₁,by rw [tip_send];exact slide_add x h₂⟩,
      a,ha,hg,by rw [transport_smul,transport_edge]⟩
  · rcases hB with rfl|⟨y,hy,z,hz,rfl⟩
    · exact .inl (by simp [transport])
    exact .inr ⟨_,slide_add x hy,_,slide_add x hz,transport_trans _ _ _⟩


def relocate (x : X l) (p : Plan l) : Plan l := p.map fun a => (a.1, transport x a.2)

theorem relocate_legal {p : Plan l} (h : Legal g D p) (x : X l) :
    Legal g (slide D x) (relocate x p) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact ⟨(h b hb).1,(h b hb).2.shift x⟩

theorem relocate_duration (x : X l) (p : Plan l) :
    duration (relocate x p) = duration p := by
  simp [duration,relocate,List.map_map,Function.comp_def]

theorem relocate_run (β : ℝ) (x : X l) (p : Plan l) :
    run (ham (β/2) univ) (relocate x p) = transport x (run (ham (β/2) univ) p) := by
  induction p with
  | nil => simp [run,relocate,transport_one]
  | cons a p ih =>
    change exp (a.1 • (ham (β/2) univ + transport x a.2)) *
      run (ham (β/2) univ) (relocate x p) =
      transport x (exp (a.1 • (ham (β/2) univ + a.2)) * run (ham (β/2) univ) p)
    rw [ih,transport_product,transport_exp,transport_smul,transport_sum,transport_ham]

theorem relocate_eq {β T : ℝ} {p : Plan l} {Y : M l}
    (h : run (ham (β/2) univ) p * exp ((-T) • ham (β/2) univ) = 1 + Y) (x : X l) :
    run (ham (β/2) univ) (relocate x p) * exp ((-T) • ham (β/2) univ) =
      1 + transport x Y := by
  have he := congrArg (transport x) h
  rw [transport_product,transport_exp,transport_smul,transport_ham,transport_sum,transport_one] at he
  rw [relocate_run]
  exact he

end FTOD.Patch
