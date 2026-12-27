module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

public section

/-! Erdős 607. For n ≥ 1, the number of distinct sets of line sizes attainable by n points in the real plane is strictly less than exp(2√(An)), where A = π²/12 + (log 2)²/2. A line size counts points on a line containing at least two points. Each size is counted once, regardless of how many lines have that size. -/

open Finset Real

namespace Profile607

/-- Constant in the exponential upper bound. -/
noncomputable def A : ℝ := π^2/12+(log 2)^2/2

/-- A vertical line x = a or a nonvertical line y = a*x + b. -/
inductive Line where
  | vert (a : ℝ)
  | graph (a b : ℝ)

/-- A point in the real affine plane. -/
abbrev Point := ℝ × ℝ
/-- Incidence with a vertical line or the graph of an affine function. -/
def onLine (p : Point) : Line → Prop
  | .vert a => p.1 = a
  | .graph a b => p.2 = a*p.1 + b

noncomputable section
open scoped Classical
/-- Points of P on the line L. -/
def trace (P : Finset Point) (L : Line) := P.filter (fun p => onLine p L)

/-- All distinct sizes of lines through at least two points of P. -/
def spectrum (P : Finset Point) : Finset ℕ :=
  (Ico 1 (P.card+1)).filter fun k => 2 ≤ k ∧ ∃ L, (trace P L).card = k

/-- The family of all realizable multiplicity sets on n points. -/
def profiles (n : ℕ) : Finset (Finset ℕ) :=
  (Ico 1 (n+1)).powerset.filter (fun s => ∃ P : Finset Point, P.card = n ∧ spectrum P = s)

end

variable {α : Type*} [DecidableEq α]

theorem peel (s : Finset ℕ) (P : Finset α) (B : ℕ → Finset α) (d : ℕ)
    (sub : ∀ k ∈ s, B k ⊆ P)
    (sizes : ∀ k ∈ s, k - d ≤ (B k).card)
    (linear : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (B i ∩ B j).card ≤ 1) :
    ∑ k ∈ s, (k - d) ≤ 2 * P.card := by
  induction s using Finset.induction_on_max generalizing P B d with
  | empty => simp
  | insert m s lt ih =>
    have hm : m ∈ insert m s := mem_insert_self m s
    have inc : ∀ i ∈ s, i ∈ insert m s := fun _ h => mem_insert_of_mem h
    have hrec := ih (P \ B m) (fun i => B i \ B m) (d + 1)
      (fun i hi => sdiff_subset_sdiff (sub i (inc i hi)) (Subset.refl _))
      (by
        intro i hi
        have h := linear i (inc i hi) m hm (lt i hi).ne
        have e := card_sdiff_add_card_inter (B i) (B m)
        have z := sizes i (inc i hi)
        omega)
      (by
        intro i hi j hj hij
        exact le_trans (card_le_card (inter_subset_inter sdiff_subset sdiff_subset))
          (linear i (inc i hi) j (inc j hj) hij))
    have count : (s.filter (fun k => d < k)).card ≤ m - d := by
      rw [← Nat.card_Ico d m]
      exact card_le_card fun i hi => by
        obtain ⟨his,hdi⟩ := mem_filter.mp hi
        exact mem_Ico.mpr ⟨hdi.le, lt _ his⟩
    have split : ∑ k ∈ s, (k - d) =
        ∑ k ∈ s, (k - (d+1)) + (s.filter (fun k => d < k)).card := by
      have hb := Finset.sum_boole (R := ℕ) (fun k : ℕ => d < k) s
      rw [Nat.cast_id] at hb
      rw [← hb]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ => by split <;> omega
    rw [sum_insert (show m ∉ s from fun h => (lt m h).false), split]
    rw [card_sdiff_of_subset (sub m hm)] at hrec
    have hm1 := sizes m hm
    have hm2 := card_le_card (sub m hm)
    omega


theorem union_cost (s : Finset ℕ) (P : Finset α) (B : ℕ → Finset α) (d : ℕ)
    (sub : ∀ k ∈ s, B k ⊆ P)
    (sizes : ∀ k ∈ s, k - d ≤ (B k).card)
    (linear : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (B i ∩ B j).card ≤ 1) :
    2 * ∑ k ∈ s, (k - d) + s.card ≤ 2 * P.card + s.card*s.card := by
  induction s using Finset.induction_on_max generalizing P B d with
  | empty => simp
  | insert m s lt ih =>
    have hm : m ∈ insert m s := mem_insert_self m s
    have inc : ∀ i ∈ s, i ∈ insert m s := fun _ h => mem_insert_of_mem h
    have hrec := ih (P \ B m) (fun i => B i \ B m) (d + 1)
      (fun i hi => sdiff_subset_sdiff (sub i (inc i hi)) (Subset.refl _))
      (by
        intro i hi
        have h := linear i (inc i hi) m hm (lt i hi).ne
        have e := card_sdiff_add_card_inter (B i) (B m)
        have z := sizes i (inc i hi)
        omega)
      (by
        intro i hi j hj hij
        exact le_trans (card_le_card (inter_subset_inter sdiff_subset sdiff_subset))
          (linear i (inc i hi) j (inc j hj) hij))
    have count := card_filter_le s (fun k => d < k)
    have split : ∑ k ∈ s, (k - d) =
        ∑ k ∈ s, (k - (d+1)) + (s.filter (fun k => d < k)).card := by
      have hb := Finset.sum_boole (R := ℕ) (fun k : ℕ => d < k) s
      rw [Nat.cast_id] at hb
      rw [← hb]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ => by split <;> omega
    rw [sum_insert (show m ∉ s from fun h => (lt m h).false), split]
    rw [card_sdiff_of_subset (sub m hm)] at hrec
    have hm1 := sizes m hm
    have hm2 := card_le_card (sub m hm)
    rw [card_insert_of_notMem (show m ∉ s from fun h => (lt m h).false)]
    have he : P.card - (B m).card + (B m).card = P.card := Nat.sub_add_cancel hm2
    nlinarith

/-- Expand log(1+x) as the difference of two positive series. -/
lemma log_pair {x : ℝ} (p : 0 < x) (u : x < 1) :
    HasSum (fun m : ℕ => (x^(m+1) - (x^2)^(m+1))/((m:ℝ)+1)) (log (x+1)) := by
  have a := Real.hasSum_pow_div_log_of_abs_lt_one (x:=x) (by rwa [abs_of_pos p])
  have b := Real.hasSum_pow_div_log_of_abs_lt_one (x:=x^2) (by
    rw [abs_of_pos (by positivity)];nlinarith)
  have e : -log (1-x) - -log (1-x^2) = log (x+1) := by
    rw [show 1-x^2=(1-x)*(x+1) by ring,Real.log_mul (by linarith) (by linarith)]
    ring
  rw [← e]
  exact (a.sub b).congr_fun (by intro m; simp [sub_div])

lemma geom_diff (n : ℕ) {x : ℝ} (px : 0 < x) :
    ∑ k ∈ Ico 1 (n+1), (exp (-x)^k - (exp (-x)^2)^k) ≤ 1/(2*x) := by
  let r := exp (-x)
  have pr : 0 < r := exp_pos _
  have ur : r < 1 := (Real.exp_lt_one_iff).2 (by linarith)
  have ss := (hasSum_geometric_of_lt_one pr.le ur).sub
    (hasSum_geometric_of_lt_one (sq_nonneg r) (show r^2 < 1 by nlinarith))
  have step := ss.summable.sum_le_tsum (Ico 1 (n+1)) (fun k _ =>
    sub_nonneg.mpr (pow_le_pow_left₀ (sq_nonneg r) (show r^2 ≤ r by nlinarith) k))
  rw [ss.tsum_eq] at step
  apply step.trans
  have val : (1-r)⁻¹-(1-r^2)⁻¹ = 1/(exp x-exp (-x)) := by
    have hr : exp x = r⁻¹ := by unfold r; rw [Real.exp_neg, inv_inv]
    rw [hr]
    change _ = 1/(r⁻¹-r)
    have h1 : 0 < 1-r := by linarith
    have h2 : 0 < 1-r^2 := by nlinarith
    have h3 : 0 < r⁻¹-r := by rw [← hr]; exact sub_pos.mpr (exp_lt_exp.mpr (by linarith))
    field_simp
    ring
  rw [val]
  have e := Real.self_le_sinh_iff.mpr px.le
  rw [Real.sinh_eq] at e
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma log_cost (n : ℕ) (h : ℝ) (hp : 0 < h) :
    ∑ k ∈ Ico 1 (n+1), log (exp (-(k:ℝ)/h)+1) ≤ h*π^2/12 := by
  let r (k : ℕ) := exp (-(k:ℝ)/h)
  let f (k m : ℕ) := ((r k)^(m+1)-((r k)^2)^(m+1))/((m:ℝ)+1)
  have series : HasSum (fun m => ∑ k ∈ Ico 1 (n+1), f k m)
      (∑ k ∈ Ico 1 (n+1), log (exp (-(k:ℝ)/h)+1)) := by
    apply hasSum_sum (f:=f)
    intro k hk
    have kp : 0 < (k:ℝ) := by exact_mod_cast (mem_Ico.mp hk).1
    apply log_pair (exp_pos _)
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by linarith) hp
  have z : HasSum (fun m : ℕ => (1:ℝ) / ((m:ℝ)+1)^2) (π^2/6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have goal := z.mul_left (h/2)
  rw [show h*π^2/12 = h/2*(π^2/6) by ring]
  refine hasSum_le (fun m => ?_) series goal
  let x := ((m:ℝ)+1)/h
  have px : 0 < x := by unfold x; positivity
  have e (k : ℕ) : (r k)^(m+1) = exp (-x)^k := by
    unfold r x
    rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul]
    push_cast; congr 1;ring
  have d (k : ℕ) : ((r k)^2)^(m+1) = (exp (-x)^2)^k := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,e,← pow_mul,Nat.mul_comm,pow_mul]
  unfold f
  simp_rw [d,e]
  rw [← Finset.sum_div]
  refine le_trans (div_le_div_of_nonneg_right (geom_diff n px) (by positivity)) ?_
  unfold x
  apply le_of_eq
  field_simp

/-- A finite product misses at least its next strictly positive log term. -/
lemma log_cost_strict (n : ℕ) (h : ℝ) (hp : 0 < h) :
    ∑ k ∈ Ico 1 (n+1), log (exp (-(k:ℝ)/h)+1) < h*π^2/12 := by
  refine lt_of_lt_of_le ?_ (log_cost (n+1) h hp)
  rw [sum_Ico_succ_top (show 1 ≤ n+1 by omega)]
  exact lt_add_of_pos_right _ (Real.log_pos (lt_add_of_pos_left _ (Real.exp_pos _)))

lemma weighted_strict (n : ℕ) (h : ℝ) (hh : 0 < h) :
    ∑ s ∈ (Ico 1 (n+1)).powerset, exp (-((∑ k ∈ s,k : ℕ):ℝ)/h) < exp (h*π^2/12) := by
  let w (k : ℕ) := exp (-(k:ℝ)/h)
  calc
    _ = ∑ s ∈ (Ico 1 (n+1)).powerset, ∏ k ∈ s, w k := by
      refine sum_congr rfl fun s _ => ?_
      unfold w
      rw [← Real.exp_sum]
      push_cast
      simp only [div_eq_mul_inv, ← sum_mul, sum_neg_distrib]
    _ = ∏ k ∈ Ico 1 (n+1), (w k + 1) := (prod_add_one _).symm
    _ < _ := by
      have hw (k : ℕ) : 0 < w k + 1 := by unfold w; positivity
      rw [← Real.log_lt_log_iff (Finset.prod_pos (fun k _ => hw k)) (exp_pos _),
        Real.log_exp,Real.log_prod (fun k _ => (hw k).ne')]
      exact log_cost_strict n h hh

lemma weighted_optimal (n : ℕ) (h : ℝ) (hh : 0 < h) :
    ∑ s ∈ (Ico 1 (n+1)).powerset, exp (-((∑ k ∈ s,k : ℕ):ℝ)/h) ≤ exp (h*π^2/12) := by
  exact (weighted_strict n h hh).le

/-- Select the j largest entries, cutting a decreasing diagram at its diagonal. -/
lemma cut (s : Finset ℕ) : ∃ t ⊆ s, (∀ k ∈ t, t.card ≤ k) ∧
    ∀ k ∈ s, k ∉ t → k ≤ t.card := by
  let D := (range (s.card+1)).filter (fun j => j ≤ (s.filter (j ≤ ·)).card)
  have ne : D.Nonempty := ⟨0,by simp [D]⟩
  let j := D.max' ne
  have h : j ≤ (s.filter (j ≤ ·)).card := (mem_filter.mp (max'_mem D ne)).2
  let t := s.filter (j < ·)
  have ub : t.card ≤ j := by
    by_contra! b
    have h' : j+1 ∈ D := mem_filter.mpr ⟨mem_range.mpr (by
      have : t.card ≤ s.card := card_filter_le _ _
      omega),b⟩
    have : j+1 ≤ j := le_max' _ _ h'
    omega
  by_cases eq : t.card = j
  · refine ⟨t,filter_subset _ _,fun k hk => eq.le.trans (mem_filter.mp hk).2.le,?_⟩
    intro k hk hne
    rw [eq]
    exact le_of_not_gt fun e => hne (mem_filter.mpr ⟨hk,e⟩)
  · have sub : s.filter (j ≤ ·) ⊆ insert j t := by
      intro k hk
      obtain ⟨mem,le⟩ := mem_filter.mp hk
      rcases le.eq_or_lt with rfl|l
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem,l⟩)
    have bound := card_le_card sub
    have size := card_insert_le j t
    have e : (s.filter (j ≤ ·)).card = j := by omega
    refine ⟨_,filter_subset (j ≤ ·) s,fun k hk => e.le.trans (mem_filter.mp hk).2,?_⟩
    intro k hk hne
    rw [e]
    exact le_of_not_gt fun l => hne (mem_filter.mpr ⟨hk,l.le⟩)

def Good (n : ℕ) (s T : Finset ℕ) : Prop :=
  T ⊆ Ico 1 (n+1) ∧ 2*(∑ k ∈ T,k)+T.card*(T.card-1) ≤ 2*n ∧
  s \ T.image (· + (T.card-1)) ⊆ Ico 2 (T.card+1) ∧ T.image (· + (T.card-1)) ⊆ s

lemma encode (n : ℕ) (s : Finset ℕ) (sub : s ⊆ Ico 2 (n+1))
    (cost : ∀ t ⊆ s, 2*(∑ k ∈ t,k)+t.card ≤ 2*n+t.card*t.card) :
    ∃ T, Good n s T := by
  obtain ⟨t,ts,l,u⟩ := cut s
  let d := t.card-1
  let T := t.image (· - d)
  have le (k) (hk : k ∈ t) : d < k := by
    have := l k hk
    have := card_pos.mpr (show t.Nonempty from ⟨k,hk⟩)
    unfold d; omega
  have inj : Set.InjOn (· - d) (t : Set ℕ) := by
    intro x hx y hy e
    change x-d = y-d at e
    have := le x hx; have := le y hy;omega
  have c : T.card = t.card := card_image_iff.mpr inj
  have recov : T.image (· + (T.card-1)) = t := by
    rw [c]
    unfold T
    rw [image_image]
    exact image_congr (g:=id) (fun k hk => Nat.sub_add_cancel (le k hk).le) |>.trans image_id
  refine ⟨T,?_,?_,?_,by rw [recov];exact ts⟩
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    have := mem_Ico.mp (sub (ts hk))
    have := le k hk
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · have e : (∑ k ∈ T,k) + t.card*d = ∑ k ∈ t,k := by
      unfold T
      rw [sum_image inj, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_congr rfl (fun k hk => Nat.sub_add_cancel (le k hk).le)
    rw [c]
    have ed : t.card*d+t.card = t.card*t.card := by
      unfold d;cases t.card with
      | zero => simp
      | succ a => simp;ring
    change 2*_ + t.card*d ≤ _
    nlinarith [cost t ts]
  · rw [recov,c]
    intro k hk
    obtain ⟨m,e⟩ := mem_sdiff.mp hk
    exact mem_Ico.mpr ⟨(mem_Ico.mp (sub m)).1,Nat.lt_succ_of_le (u k m e)⟩

lemma fiber (n : ℕ) (G : Finset (Finset ℕ)) (T : Finset ℕ)
    (good : ∀ s ∈ G, Good n s T) : G.card ≤ 2^(T.card-1) := by
  let A := T.image (· + (T.card-1))
  have b : G.card ≤ (Ico 2 (T.card+1)).powerset.card := by
    apply card_le_card_of_injOn (fun s => s \ A)
    · exact fun s hs => mem_powerset.mpr (good s hs).2.2.1
    · intro s hs t ht he
      change s \ A = t \ A at he
      have h₁ : A ⊆ s := (good s hs).2.2.2
      have h₂ : A ⊆ t := (good t ht).2.2.2
      rw [← sdiff_union_of_subset h₁,he,sdiff_union_of_subset h₂]
  rwa [card_powerset,Nat.card_Ico,show T.card+1-2=T.card-1 by omega] at b

lemma discount (n : ℕ) (T : Finset ℕ) (h : ℝ) (hp : 0 < h)
    (cost : 2*(∑ k ∈ T,k)+T.card*(T.card-1) ≤ 2*n) :
    (2:ℝ)^(T.card-1) * exp (-(n:ℝ)/h-h*(log 2)^2/2) ≤ exp (-((∑ k ∈ T,k : ℕ):ℝ)/h) := by
  have two : (2:ℝ) ≤ exp (log 2) := le_of_eq (Real.exp_log (by norm_num)).symm
  let d : ℝ := ↑(T.card-1)
  have bound : 2*((∑ k ∈ T,k : ℕ):ℝ)+d*d ≤ 2*n := by
    unfold d
    exact_mod_cast (show 2*(∑ k ∈ T,k)+(T.card-1)*(T.card-1) ≤ 2*n by
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _) cost)
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) two _)
    (exp_pos _).le) ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  apply (le_div_iff₀ hp).mpr
  have e : -(n:ℝ)/h*h = -n := div_mul_cancel₀ _ hp.ne'
  change (d*(log 2)+_) * h ≤ _
  nlinarith [sq_nonneg (d-h*log 2)]


theorem improved_strict (n : ℕ) (hn : 0 < n) (F : Finset (Finset ℕ))
    (hsub : ∀ s ∈ F, s ⊆ Ico 2 (n+1))
    (cost : ∀ s ∈ F, ∀ t ⊆ s, 2*(∑ k ∈ t,k)+t.card ≤ 2*n+t.card*t.card) :
    (F.card : ℝ) < exp (2*√(A*(n:ℝ))) := by
  have ap : 0 < A := by unfold A; positivity
  let h := √(A*(n:ℝ))/A
  have hp : 0 < h := by unfold h; positivity
  have code : ∀ s, ∃ T, s ∈ F → Good n s T := by
    intro s
    by_cases hs : s ∈ F
    · obtain ⟨T,t⟩ := encode n s (hsub s hs) (cost s hs)
      exact ⟨T,fun _ => t⟩
    exact ⟨∅,fun m => (hs m).elim⟩
  choose f hf using code
  have maps : ∀ s ∈ F, f s ∈ (Ico 1 (n+1)).powerset :=
    fun s hs => mem_powerset.mpr (hf s hs).1
  let w := -(n:ℝ)/h-h*(log 2)^2/2
  have low : (F.card : ℝ) * exp w < exp (h*π^2/12) := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_fiberwise_of_maps_to maps]
    refine lt_of_le_of_lt (sum_le_sum ?_) (weighted_strict n h hp)
    intro T _
    let G := F.filter (fun s => f s = T)
    have gs : ∀ s ∈ G, Good n s T := by
      intro s hs
      obtain ⟨m,e⟩ := mem_filter.mp hs
      rw [← e]; exact hf s m
    by_cases e : G.Nonempty
    · obtain ⟨s,m⟩ := e
      rw [sum_const,nsmul_eq_mul]
      have c : (G.card:ℝ) ≤ 2^(T.card-1) := by exact_mod_cast fiber n G T gs
      exact (mul_le_mul_of_nonneg_right c (exp_pos _).le).trans (discount n T h hp (gs s m).2.1)
    · rw [show F.filter (fun s => f s = T) = ∅ from not_nonempty_iff_eq_empty.mp e,sum_empty]
      exact (exp_pos _).le
  have key : h*π^2/12-w = 2*√(A*(n:ℝ)) := by
    have ha : h*A = √(A*(n:ℝ)) := div_mul_cancel₀ _ ap.ne'
    have e : (n:ℝ)/h = h*A := by
      apply (div_eq_iff hp.ne').mpr
      apply mul_right_cancel₀ ap.ne'
      rw [mul_assoc (h*A) h A,ha,← sq,Real.sq_sqrt (by positivity),mul_comm]
    unfold w
    rw [neg_div,e,← ha]
    unfold A; ring
  rw [← key,Real.exp_sub]
  exact (lt_div_iff₀ (exp_pos w)).mpr low

theorem improved (n : ℕ) (hn : 0 < n) (F : Finset (Finset ℕ))
    (hsub : ∀ s ∈ F, s ⊆ Ico 2 (n+1))
    (cost : ∀ s ∈ F, ∀ t ⊆ s, 2*(∑ k ∈ t,k)+t.card ≤ 2*n+t.card*t.card) :
    (F.card : ℝ) ≤ exp (2*√(A*(n:ℝ))) := by
  exact (improved_strict n hn F hsub cost).le

/-- Each profile is witnessed by one block of each recorded size.
The underlying set of points and the witnesses may depend on the profile. -/
theorem blocks_strict (n : ℕ) (hn : 0 < n) (F : Finset (Finset ℕ))
    (realized : ∀ s ∈ F, ∃ (P : Finset α) (B : ℕ → Finset α),
      P.card = n ∧ (∀ k ∈ s, 2 ≤ k ∧ B k ⊆ P ∧ (B k).card = k) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (B i ∩ B j).card ≤ 1)) :
    (F.card : ℝ) < exp (2*√(A*(n:ℝ))) := by
  apply improved_strict n hn
  · intro s hs k hk
    obtain ⟨P, B, hP, hw, _⟩ := realized s hs
    obtain ⟨hmin, hsub, hk'⟩ := hw k hk
    have := card_le_card hsub
    exact mem_Ico.mpr ⟨hmin, by omega⟩
  · intro s hs t ht
    obtain ⟨P, B, hP, hw, hlin⟩ := realized s hs
    have cost := union_cost t P B 0
      (fun k hk => (hw k (ht hk)).2.1)
      (fun k hk => by simp [(hw k (ht hk)).2.2])
      (fun i hi j hj => hlin i (ht hi) j (ht hj))
    simpa [hP] using cost

lemma unique_inter {L M : Line} (hne : L ≠ M) {p q : Point}
    (hp : onLine p L) (hp' : onLine p M) (hq : onLine q L) (hq' : onLine q M) :
    p = q := by
  cases L <;> cases M <;> simp only [onLine] at *
  · exact False.elim (hne (by rw [← hp, ← hp']))
  · exact Prod.ext (by rw [hp,hq]) (by rw [hp',hq',hp,hq])
  · exact Prod.ext (by rw [hp',hq']) (by rw [hp,hq,hp',hq'])
  · rename_i a b c d
    have hac : a ≠ c := by
      intro h
      subst c
      have he : b = d := by linarith
      exact hne (by rw [he])
    have mul : (a-c)*(p.1-q.1) = 0 := by linarith
    have hx := sub_eq_zero.mp ((mul_eq_zero.mp mul).resolve_left (sub_ne_zero.mpr hac))
    exact Prod.ext hx (by rw [hp,hq,hx])

noncomputable section
open scoped Classical
theorem total (P : Finset Point) : ∑ k ∈ spectrum P, k ≤ 2 * P.card := by
  have existsLine : ∀ k : ℕ, ∃ L : Line, k ∈ spectrum P → (trace P L).card = k := by
    intro k
    by_cases hk : k ∈ spectrum P
    · obtain ⟨L,hL⟩ := (mem_filter.mp hk).2.2
      exact ⟨L,fun _ => hL⟩
    · exact ⟨.vert 0, fun h => (hk h).elim⟩
  choose line size using existsLine
  have h := peel (spectrum P) P (fun k => trace P (line k)) 0
    (fun _ _ => filter_subset _ _) (fun k hk => by simp [size k hk])
    (by
      intro i hi j hj hij
      have diff : line i ≠ line j := by
        intro eq
        apply hij
        rw [← size i hi, ← size j hj, eq]
      apply Finset.card_le_one.mpr
      intro p hp q hq
      simp only [mem_inter, trace, mem_filter] at hp hq
      exact unique_inter diff hp.1.2 hp.2.2 hq.1.2 hq.2.2)
  simpa using h

theorem mem_spectrum (P : Finset Point) (k : ℕ) :
    k ∈ spectrum P ↔ 2 ≤ k ∧ ∃ L, (trace P L).card = k := by
  refine ⟨fun h => (mem_filter.mp h).2, ?_⟩
  rintro ⟨hk,L,hL⟩
  have le : (trace P L).card ≤ P.card := card_le_card (filter_subset _ _)
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,hk,L,hL⟩

theorem mem_profiles (n : ℕ) (s : Finset ℕ) :
    s ∈ profiles n ↔ ∃ P : Finset Point, P.card = n ∧ spectrum P = s := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · rintro ⟨P,rfl,rfl⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), P, rfl, rfl⟩

theorem cost_plane (P : Finset Point) (t : Finset ℕ) (ht : t ⊆ spectrum P) :
    2*(∑ k ∈ t,k)+t.card ≤ 2*P.card+t.card*t.card := by
  have existsLine : ∀ k : ℕ, ∃ L : Line, k ∈ spectrum P → (trace P L).card = k := by
    intro k
    by_cases hk : k ∈ spectrum P
    · obtain ⟨L,hL⟩ := (mem_filter.mp hk).2.2
      exact ⟨L,fun _ => hL⟩
    · exact ⟨.vert 0, fun h => (hk h).elim⟩
  choose line size using existsLine
  have h := union_cost t P (fun k => trace P (line k)) 0
    (fun _ _ => filter_subset _ _) (fun k hk => by simp [size k (ht hk)])
    (by
      intro i hi j hj hij
      have diff : line i ≠ line j := by
        intro eq
        apply hij
        rw [← size i (ht hi), ← size j (ht hj), eq]
      apply Finset.card_le_one.mpr
      intro p hp q hq
      simp only [mem_inter, trace, mem_filter] at hp hq
      exact unique_inter diff hp.1.2 hp.2.2 hq.1.2 hq.2.2)
  simpa using h

theorem profile_bound (n : ℕ) (hn : 0 < n) :
    ((profiles n).card : ℝ) < exp (2*√((π^2/12 + (log 2)^2/2)*(n:ℝ))) := by
  change ((profiles n).card : ℝ) < exp (2*√(A*(n:ℝ)))
  apply improved_strict n hn
  · intro s hs
    obtain ⟨P,rfl,rfl⟩ := (mem_profiles n s).mp hs
    intro k hk
    exact mem_Ico.mpr ⟨(mem_filter.mp hk).2.1,(mem_Ico.mp (mem_filter.mp hk).1).2⟩
  · intro s hs
    obtain ⟨P,rfl,rfl⟩ := (mem_profiles n s).mp hs
    exact cost_plane P

/-- Count the distinct sets of line sizes on n real points. The two alternatives
are the vertical lines and graphs of affine functions. -/
theorem erdos_607_strict (n : ℕ) (hn : 0 < n) :
    let sizes := fun P : Finset (ℝ × ℝ) =>
      (Ico 1 (P.card+1)).filter fun k => 2 ≤ k ∧
        ((∃ a : ℝ, (P.filter fun p => p.1 = a).card = k) ∨
         (∃ a b : ℝ, (P.filter fun p => p.2 = a*p.1 + b).card = k))
    let sets := (Ico 1 (n+1)).powerset.filter fun s =>
      ∃ P : Finset (ℝ × ℝ), P.card = n ∧ sizes P = s
    (sets.card : ℝ) < exp (2*√((π^2/12 + (log 2)^2/2)*(n:ℝ))) := by
  intro sizes sets
  have same (P : Finset (ℝ × ℝ)) : sizes P = spectrum P := by
    have hv (a : ℝ) : (P.filter fun p => p.1 = a) = trace P (.vert a) := by
      unfold trace
      apply Finset.filter_congr
      intro p _
      rfl
    have hg (a b : ℝ) : (P.filter fun p => p.2 = a*p.1 + b) = trace P (.graph a b) := by
      unfold trace
      apply Finset.filter_congr
      intro p _
      rfl
    unfold sizes spectrum
    apply Finset.filter_congr
    intro k _
    apply and_congr_right
    intro _
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, b, hab⟩)
      · exact ⟨.vert a, by rw [← hv]; exact ha⟩
      · exact ⟨.graph a b, by rw [← hg]; exact hab⟩
    · rintro ⟨L, hL⟩
      cases L with
      | vert a => exact Or.inl ⟨a, by rw [hv]; exact hL⟩
      | graph a b => exact Or.inr ⟨a, b, by rw [hg]; exact hL⟩
  have hs : sets = profiles n := by
    unfold sets profiles
    apply Finset.filter_congr
    intro s _
    constructor
    · rintro ⟨P, hp, e⟩
      exact ⟨P, hp, (same P).symm.trans e⟩
    · rintro ⟨P, hp, e⟩
      exact ⟨P, hp, (same P).trans e⟩
  rw [hs]
  exact profile_bound n hn

theorem erdos_607 (n : ℕ) (hn : 0 < n) :
    ((profiles n).card : ℝ) ≤ exp (2*√(A*(n:ℝ))) := by
  exact (profile_bound n hn).le

end

open Filter
open scoped Topology

/-- The real logarithm divided by the square root of the point count. -/
noncomputable def ratio (n : ℕ) := log ((profiles n).card : ℝ) / √(n:ℝ)

theorem ratio_lt (n : ℕ) (hn : 0 < n) : ratio n < 2*√A := by
  have ha : 0 < A := by unfold A; positivity
  have h : ((profiles n).card : ℝ) < exp (2*√(A*(n:ℝ))) := profile_bound n hn
  rw [Real.sqrt_mul ha.le, ← mul_assoc] at h
  unfold ratio
  apply (div_lt_iff₀ (by positivity : 0 < √(n:ℝ))).mpr
  by_cases hz : (profiles n).card = 0
  · rw [hz, Nat.cast_zero, Real.log_zero]; positivity
  exact (Real.log_lt_iff_lt_exp (by positivity)).mpr h

theorem ratio_le (n : ℕ) (hn : 0 < n) : ratio n ≤ 2*√A := by
  exact (ratio_lt n hn).le

end Profile607

#print axioms Profile607.mem_spectrum
#print axioms Profile607.mem_profiles
#print axioms Profile607.erdos_607
#print axioms Profile607.improved
#print axioms Profile607.ratio_le
#print axioms Profile607.log_cost_strict
#print axioms Profile607.weighted_strict
#print axioms Profile607.improved_strict
#print axioms Profile607.erdos_607_strict
#print axioms Profile607.ratio_lt
#print axioms Profile607.blocks_strict
