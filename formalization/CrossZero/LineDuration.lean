module

public import CrossZero.LineCut

@[expose] public section

/-! The implicit flight time of every neighboring initial point,
with the height, field and duration varied independently. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Bridge
open Horizontal Fiber
variable {n : ℕ} {K : Set BasePoint} {a c k l s T v : ℝ} {b : Chart K (n+1)}

abbrev Launch := Settings × Plane
abbrev Input := Launch × ℝ

def init (a k l T : ℝ) : Launch := (atLimit a k,line k l T)
def adjust (x : Input) : FieldPoint := ((x.1.1,x.2),x.1.2)
def trial (c : ℝ) (x : Input) : Plane := finish c (adjust x)
def equation (b : Chart K (n+1)) (c v : ℝ) (x : Input) :=
  Section.normal b c x.1.1 (trial c x) - v

@[fun_prop] lemma adjust_c {j : ℕ∞ω} : ContDiff ℝ j adjust := by unfold adjust;fun_prop

namespace Cut
variable (h : Cut b c v a k l T s)
include h

lemma limit : trial c (init a k l T,s) = rayPoint k l T s := finish_ray c h.ray h.reg h.part

lemma local_trial : ContDiffAt ℝ (n+2:ℕ) (trial c) (init a k l T,s) ∧
    ∀ᶠ x in 𝓝 (init a k l T,s),
      ∃ w, Arc (rhs c) (domain c) (x.1.1,x.2) x.1.2 w ∧ trial c x = w 1 := by
  obtain ⟨hc,he⟩ := (reference c h.ray h.reg h.part).local (n := n+1) (domain_open c) (rhs_c c)
  have ht : Tendsto adjust (𝓝 (init a k l T,s)) (𝓝 ((atLimit a k,s),line k l T)) :=
    (adjust_c (j := 1)).continuous.tendsto _
  have h' := ht.eventually he
  exact ⟨hc.comp _ (f := adjust) adjust_c.contDiffAt,h'⟩

lemma duration : ∃ τ : Launch → ℝ, τ (init a k l T) = s ∧
    ContDiffAt ℝ (n+2:ℕ) τ (init a k l T) ∧
    ∀ᶠ x in 𝓝 (init a k l T), Section.normal b c x.1 (trial c (x,τ x)) = v := by
  have hl : (trial c (init a k l T,s)).1 < 0 := by rw [h.limit];exact ray_left h.ray h.reg s
  have hc : ContDiffAt ℝ (n+2:ℕ) (equation b c v) (init a k l T,s) :=
    ((Section.normal_c b c (atLimit a k) hl).comp (init a k l T,s)
      (f := fun x => (x.1.1,trial c x)) (contDiffAt_fst.fst.prodMk h.local_trial.1)).sub contDiffAt_const
  have h₀ : equation b c v (init a k l T,s) = 0 := by rw [equation,h.limit];exact sub_eq_zero.mpr h.level
  obtain ⟨d,hd,he⟩ := (along_slope h.ray h.reg h.part.2 h.valid).2
  have hv : HasDerivAt (fun t => equation b c v (init a k l T,t)) d s := by
    apply (he.sub_const v).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h.part.1 h.part.2] with t ht
    have hh : trial c (init a k l T,t) = rayPoint k l T t := finish_ray c h.ray h.reg ht
    rw [equation,hh];rfl
  obtain ⟨τ,hτ,hc',ht,_⟩ := Saddle.implicit_finite (Nat.succ_pos _) hc h₀ hv hd.ne
  exact ⟨τ,hτ,hc',ht.mono fun _ hx => sub_eq_zero.mp hx⟩

end Cut
end CrossZero.UpperArc.Bridge
