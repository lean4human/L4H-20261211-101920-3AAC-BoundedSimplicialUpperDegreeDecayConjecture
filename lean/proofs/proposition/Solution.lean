-- trureturing-ref: 8f6665986e9e3633797174301078adc33d6dbf40
import Target
import D5.S3.Combinatorics.Graph.PerronFrobenius.MCMCSupplier.LinearAlgebra.Matrix.PerronFrobenius.Primitive

open Finset

def SimplicialGrowth.newFaces {V : Type} [DecidableEq V] (m : ℕ)
    (old : Finset (Finset V)) (newVertex : Finset V → V) : Finset (Finset V) :=
  (old.filter (fun parent => parent.card ≤ m)).biUnion
    (fun parent => parent.powerset.image (fun face => insert (newVertex parent) face))

def SimplicialGrowth.generation {V : Type} [DecidableEq V] (m : ℕ) (root : V)
    (fresh : ℕ → Finset V → V) : ℕ → Finset (Finset V) :=
  Nat.rec ({{root}} : Finset (Finset V))
    (fun step old => old ∪ SimplicialGrowth.newFaces m old (fresh (step + 1)))

def SimplicialGrowth.cofaces {V : Type} [DecidableEq V] (faces : Finset (Finset V))
    (base : Finset V) : Finset (Finset V) :=
  faces.filter (fun face => base ⊆ face ∧ face.card = base.card + 1)

theorem SimplicialGrowth.mem_newFaces {V : Type} [DecidableEq V] {m : ℕ}
    {old : Finset (Finset V)} {newVertex : Finset V → V} {face : Finset V} :
    face ∈ SimplicialGrowth.newFaces m old newVertex ↔
      ∃ parent ∈ old, parent.card ≤ m ∧
        ∃ child ⊆ parent, insert (newVertex parent) child = face := by
  simp only [SimplicialGrowth.newFaces, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_image, Finset.mem_powerset]
  tauto

theorem SimplicialGrowth.origin {V : Type} [DecidableEq V] (m : ℕ) (root : V)
    (fresh : ℕ → Finset V → V) (n : ℕ) :
    ∀ face ∈ SimplicialGrowth.generation m root fresh n, ∀ x ∈ face,
      x = root ∨ ∃ s ≤ n, ∃ parent, x = fresh s parent := by
  induction n with
  | zero =>
    intro face face_mem x x_mem
    change face ∈ ({{root}} : Finset (Finset V)) at face_mem
    simp only [Finset.mem_singleton] at face_mem
    rw [face_mem] at x_mem
    exact Or.inl (Finset.mem_singleton.mp x_mem)
  | succ n ih =>
    intro face face_mem x x_mem
    change face ∈ SimplicialGrowth.generation m root fresh n ∪
      SimplicialGrowth.newFaces m (SimplicialGrowth.generation m root fresh n) (fresh (n + 1))
      at face_mem
    have prev {parent : Finset V}
        (parent_mem : parent ∈ SimplicialGrowth.generation m root fresh n)
        (x_parent : x ∈ parent) :
        x = root ∨ ∃ s ≤ n + 1, ∃ parent, x = fresh s parent := by
      obtain same | ⟨s, le, parent, eq⟩ := ih parent parent_mem x x_parent
      · exact Or.inl same
      · exact Or.inr ⟨s, by omega, parent, eq⟩
    rcases Finset.mem_union.mp face_mem with old_mem | new_mem
    · exact prev old_mem x_mem
    · obtain ⟨parent, parent_mem, _, child, child_sub, rfl⟩ :=
        SimplicialGrowth.mem_newFaces.mp new_mem
      rcases Finset.mem_insert.mp x_mem with eq | in_child
      · exact Or.inr ⟨n + 1, le_rfl, parent, eq⟩
      · exact prev parent_mem (child_sub in_child)

theorem SimplicialGrowth.fresh_not_mem {V : Type} [DecidableEq V]
    (m : ℕ) (root : V) (fresh : ℕ → Finset V → V)
    (injective : Function.Injective (Function.uncurry fresh))
    (not_root : ∀ s σ, fresh s σ ≠ root) (n : ℕ)
    {face : Finset V} (face_mem : face ∈ SimplicialGrowth.generation m root fresh n)
    (parent : Finset V) : fresh (n + 1) parent ∉ face := by
  intro hx
  obtain same | ⟨s, le, parent', eq⟩ :=
    SimplicialGrowth.origin m root fresh n face face_mem _ hx
  · exact not_root _ _ same
  · have pair_eq : (n + 1, parent) = (s, parent') := injective eq
    have first_eq := congrArg Prod.fst pair_eq
    omega

theorem SimplicialGrowth.newCofaces {V : Type} [DecidableEq V] (m : ℕ)
    (old : Finset (Finset V)) (newVertex : Finset V → V) (base : Finset V)
    (base_mem : base ∈ old) (base_size : base.card = m)
    (fresh : ∀ parent ∈ old, newVertex parent ∉ base) :
    SimplicialGrowth.cofaces (SimplicialGrowth.newFaces m old newVertex) base =
      {insert (newVertex base) base} := by
  ext face
  simp only [SimplicialGrowth.cofaces, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨new_mem, contains, _⟩
    obtain ⟨parent, parent_mem, parent_size, child, child_sub, rfl⟩ :=
      SimplicialGrowth.mem_newFaces.mp new_mem
    have base_sub : base ⊆ child := by
      intro x x_mem
      rcases Finset.mem_insert.mp (contains x_mem) with eq | member
      · exact False.elim (fresh parent parent_mem (eq ▸ x_mem))
      · exact member
    have child_eq : child = base := by
      apply (Finset.eq_of_subset_of_card_le base_sub _).symm
      rw [base_size]
      exact (Finset.card_le_card child_sub).trans parent_size
    have parent_eq : parent = base := by
      apply (Finset.eq_of_subset_of_card_le (base_sub.trans child_sub) _).symm
      simpa only [base_size] using parent_size
    simp [child_eq, parent_eq]
  · rintro rfl
    refine ⟨SimplicialGrowth.mem_newFaces.mpr
      ⟨base, base_mem, base_size.le, base, Finset.Subset.rfl, rfl⟩, ?_, ?_⟩
    · exact Finset.subset_insert _ _
    · exact Finset.card_insert_of_notMem (fresh base base_mem)

theorem SimplicialGrowth.coface_count_succ {V : Type} [DecidableEq V]
    (m : ℕ) (root : V) (fresh : ℕ → Finset V → V)
    (injective : Function.Injective (Function.uncurry fresh))
    (not_root : ∀ s σ, fresh s σ ≠ root) (n : ℕ)
    {base : Finset V} (base_mem : base ∈ SimplicialGrowth.generation m root fresh n)
    (base_size : base.card = m) :
    (SimplicialGrowth.cofaces (SimplicialGrowth.generation m root fresh (n + 1)) base).card =
    (SimplicialGrowth.cofaces (SimplicialGrowth.generation m root fresh n) base).card + 1 := by
  let old := SimplicialGrowth.generation m root fresh n
  let latest := SimplicialGrowth.newFaces m old (fresh (n + 1))
  change ((old ∪ latest).filter _).card = (old.filter _).card + 1
  rw [Finset.filter_union]
  change (SimplicialGrowth.cofaces old base ∪ SimplicialGrowth.cofaces latest base).card = _
  have singleton : SimplicialGrowth.cofaces latest base = {insert (fresh (n + 1) base) base} :=
    SimplicialGrowth.newCofaces m old _ base base_mem base_size fun parent _ =>
      SimplicialGrowth.fresh_not_mem m root fresh injective not_root n base_mem parent
  have outside : insert (fresh (n + 1) base) base ∉ SimplicialGrowth.cofaces old base := by
    intro h
    have member_old := (Finset.mem_filter.mp h).1
    exact SimplicialGrowth.fresh_not_mem m root fresh injective not_root n member_old base
      (Finset.mem_insert_self _ _)
  rw [singleton, Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem outside]
  rfl


theorem SimplicialGrowth.mem_cofaces {V : Type} [DecidableEq V]
    {faces : Finset (Finset V)} {base face : Finset V} :
    face ∈ SimplicialGrowth.cofaces faces base ↔
      face ∈ faces ∧ base ⊆ face ∧ face.card = base.card + 1 :=
  Finset.mem_filter

theorem SimplicialGrowth.distinctStepLabels {V : Type} [DecidableEq V]
    (m : ℕ) (root : V) (fresh : ℕ → Finset V → V)
    (injective : Function.Injective (Function.uncurry fresh))
    (not_root : ∀ s σ, fresh s σ ≠ root) (n : ℕ)
    {parent : Finset V} {child : Finset V} (child_sub : child ⊆ parent)
    (parent_mem : parent ∈ SimplicialGrowth.generation m root fresh n)
    {other : Finset V} (contains : fresh (n + 1) other ∈ insert (fresh (n + 1) parent) child) :
    parent = other := by
  rcases Finset.mem_insert.mp contains with eq | mem_child
  · exact (congrArg Prod.snd
      (injective (show (Function.uncurry fresh) (n + 1, other) =
        (Function.uncurry fresh) (n + 1, parent) from eq))).symm
  · exact (SimplicialGrowth.fresh_not_mem m root fresh injective not_root n parent_mem other
      (child_sub mem_child)).elim

theorem SimplicialGrowth.newbornCofaces {V : Type} [DecidableEq V]
    (m : ℕ) (root : V) (fresh : ℕ → Finset V → V)
    (injective : Function.Injective (Function.uncurry fresh))
    (not_root : ∀ s σ, fresh s σ ≠ root) (n : ℕ)
    {parent child : Finset V}
    (parent_mem : parent ∈ SimplicialGrowth.generation m root fresh n)
    (parent_size : parent.card ≤ m)
    (child_sub : child ⊆ parent)
    (face_size : (insert (fresh (n + 1) parent) child).card = m) :
    SimplicialGrowth.cofaces (SimplicialGrowth.generation m root fresh (n + 1))
      (insert (fresh (n + 1) parent) child) =
        if parent.card = m then {insert (fresh (n + 1) parent) parent} else ∅ := by
  let old := SimplicialGrowth.generation m root fresh n
  let latest := SimplicialGrowth.newFaces m old (fresh (n + 1))
  let base := insert (fresh (n + 1) parent) child
  change SimplicialGrowth.cofaces (old ∪ latest) base = _
  have compare {face : Finset V} (h : face ∈ SimplicialGrowth.cofaces (old ∪ latest) base) :
      parent.card = m ∧ face = insert (fresh (n + 1) parent) parent := by
    obtain ⟨member, contains, size⟩ := SimplicialGrowth.mem_cofaces.mp h
    have fresh_mem : fresh (n + 1) parent ∈ face := contains (Finset.mem_insert_self _ _)
    have new_mem : face ∈ latest := by
      rcases Finset.mem_union.mp member with old_mem | new_mem
      · exact (SimplicialGrowth.fresh_not_mem m root fresh injective not_root n old_mem parent
          fresh_mem).elim
      · exact new_mem
    obtain ⟨other, other_mem, _, otherChild, other_sub, rfl⟩ :=
      SimplicialGrowth.mem_newFaces.mp new_mem
    have same : other = parent :=
      SimplicialGrowth.distinctStepLabels m root fresh injective not_root n other_sub other_mem
        fresh_mem
    subst other
    have fresh_out : fresh (n + 1) parent ∉ otherChild :=
      fun h => SimplicialGrowth.fresh_not_mem m root fresh injective not_root n parent_mem parent
        (other_sub h)
    change (insert (fresh (n + 1) parent) otherChild).card = _ at size
    rw [Finset.card_insert_of_notMem fresh_out, face_size] at size
    have sz : otherChild.card = m := by omega
    have parent_ge : m ≤ parent.card := sz ▸ Finset.card_le_card other_sub
    have parent_eq : parent.card = m := le_antisymm parent_size parent_ge
    have child_eq : otherChild = parent :=
      Finset.eq_of_subset_of_card_le other_sub (by simp only [parent_eq, sz, le_refl])
    exact ⟨parent_eq, by rw [child_eq]⟩
  split
  next parent_eq =>
    ext face
    constructor
    · intro h
      exact Finset.mem_singleton.mpr (compare h).2
    · intro h
      obtain rfl := Finset.mem_singleton.mp h
      apply SimplicialGrowth.mem_cofaces.mpr
      refine ⟨Finset.mem_union_right _ (SimplicialGrowth.mem_newFaces.mpr
        ⟨parent, parent_mem, parent_size, parent, Finset.Subset.rfl, rfl⟩), ?_, ?_⟩
      · exact Finset.insert_subset_insert _ child_sub
      · rw [Finset.card_insert_of_notMem
          (SimplicialGrowth.fresh_not_mem m root fresh injective not_root n parent_mem parent),
          parent_eq, face_size]
  next parent_ne =>
    ext face
    exact ⟨fun h => (parent_ne (compare h).1).elim, fun h => (Finset.notMem_empty _ h).elim⟩


theorem SimplicialGrowth.face_count_succ {V : Type} [DecidableEq V]
    (m : ℕ) (root : V) (fresh : ℕ → Finset V → V)
    (injective : Function.Injective (Function.uncurry fresh))
    (not_root : ∀ s σ, fresh s σ ≠ root) (n d : ℕ) :
    ((SimplicialGrowth.generation m root fresh (n + 1)).filter
        (fun face => face.card = d + 1)).card =
    ((SimplicialGrowth.generation m root fresh n).filter
        (fun face => face.card = d + 1)).card +
      ∑ parent ∈ (SimplicialGrowth.generation m root fresh n).filter
        (fun parent => parent.card ≤ m), parent.card.choose d := by
  let old := SimplicialGrowth.generation m root fresh n
  let parents := old.filter (fun parent => parent.card ≤ m)
  let latest := SimplicialGrowth.newFaces m old (fresh (n + 1))
  let born (parent : Finset V) :=
    (parent.powerset.image (fun child => insert (fresh (n + 1) parent) child)).filter
      (fun face => face.card = d + 1)
  change ((old ∪ latest).filter _).card = (old.filter _).card + ∑ parent ∈ parents, _
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  · congr 1
    have parts : (latest.filter (fun face => face.card = d + 1)) =
        parents.biUnion born := by
      apply Finset.filter_biUnion
    rw [parts, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro parent parent_mem
      have in_old : parent ∈ old := (Finset.mem_filter.mp parent_mem).1
      have outside := SimplicialGrowth.fresh_not_mem m root fresh injective not_root n
        in_old parent
      have rank_parts : born parent =
          (parent.powersetCard d).image (fun child => insert (fresh (n + 1) parent) child) := by
        ext face
        simp only [born, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨child, child_sub, rfl⟩, card_eq⟩
          rw [Finset.card_insert_of_notMem (fun h => outside (child_sub h))] at card_eq
          exact ⟨child, ⟨child_sub, by omega⟩, rfl⟩
        · rintro ⟨child, ⟨child_sub, size⟩, rfl⟩
          rw [Finset.card_insert_of_notMem (fun h => outside (child_sub h)), size]
          exact ⟨⟨child, child_sub, rfl⟩, rfl⟩
      rw [rank_parts, Finset.card_image_of_injOn, Finset.card_powersetCard]
      intro a ha b hb eq
      have not_a : fresh (n + 1) parent ∉ a :=
        fun h => outside ((Finset.mem_powersetCard.mp ha).1 h)
      have not_b : fresh (n + 1) parent ∉ b :=
        fun h => outside ((Finset.mem_powersetCard.mp hb).1 h)
      simpa only [Finset.erase_insert not_a, Finset.erase_insert not_b]
        using congrArg (fun s => s.erase (fresh (n + 1) parent)) eq
    · intro a ha b hb neq
      change Disjoint (born a) (born b)
      rw [Finset.disjoint_left]
      intro face mem_a mem_b
      change a ∈ parents at ha
      change b ∈ parents at hb
      have a_old : a ∈ old := (Finset.mem_filter.mp ha).1
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp mem_a).1
      obtain ⟨y, _, eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp mem_b).1
      have contains : fresh (n + 1) b ∈ insert (fresh (n + 1) a) x :=
        eq ▸ Finset.mem_insert_self _ _
      exact neq (SimplicialGrowth.distinctStepLabels m root fresh injective not_root n
        (Finset.mem_powerset.mp hx) a_old contains)
  · rw [Finset.disjoint_left]
    intro face old_mem latest_mem
    have in_old : face ∈ old := (Finset.mem_filter.mp old_mem).1
    obtain ⟨parent, _, _, child, _, rfl⟩ :=
      SimplicialGrowth.mem_newFaces.mp (Finset.mem_filter.mp latest_mem).1
    exact SimplicialGrowth.fresh_not_mem m root fresh injective not_root n in_old parent
      (Finset.mem_insert_self _ _)


open Filter
open scoped Topology

theorem SimplicialGrowth.tendsto_shiftedRatio (E : ℕ → ℝ) (g c : ℝ)
    (g_ne : g ≠ 0) (c_ne : c ≠ 0)
    (normalized : Tendsto (fun n => E n / g ^ n) atTop (𝓝 c)) (shift : ℕ) :
    Tendsto (fun n => E (n - shift) / E n) atTop (𝓝 ((g⁻¹) ^ shift)) := by
  have shifted := normalized.comp (tendsto_sub_atTop_nat shift)
  have divided := (shifted.div normalized c_ne).mul_const ((g⁻¹) ^ shift)
  rw [div_self c_ne, one_mul] at divided
  apply divided.congr'
  filter_upwards [eventually_ge_atTop shift] with n bound
  change (E (n - shift) / g ^ (n - shift)) / (E n / g ^ n) * (g⁻¹) ^ shift =
    E (n - shift) / E n
  have eq_pow : g ^ n = g ^ (n - shift) * g ^ shift := by
    rw [← pow_add, Nat.sub_add_cancel bound]
  rw [eq_pow, inv_pow]
  by_cases denom : E n = 0
  · simp [denom]
  · have prev_ne : g ^ (n - shift) ≠ 0 := pow_ne_zero _ g_ne
    have shift_ne : g ^ shift ≠ 0 := pow_ne_zero _ g_ne
    field_simp

theorem SimplicialGrowth.limiting_mass (E : ℕ → ℝ) (D : ℕ → ℕ → ℝ) (g c : ℝ) (m : ℕ)
    (g_one : 1 < g) (c_pos : 0 < c)
    (normalized : Tendsto (fun n => E n / g ^ n) atTop (𝓝 c))
    (zero_count : ∀ᶠ n in atTop, D 0 n = E n - ((m : ℝ) + 1) * E (n - 1))
    (pos_count : ∀ k : ℕ, 0 < k → ∀ᶠ n in atTop,
      D k n = ((m : ℝ) + 1) * (E (n - k) - E (n - (k + 1)))) :
    ∃ p : ℕ → ℝ,
      (∀ k : ℕ, Tendsto (fun n => D k n / E n) atTop (𝓝 (p k))) ∧
      ∃ A : ℝ, 0 < A ∧ Tendsto (fun k : ℕ => p k * g ^ k) atTop (𝓝 A) := by
  have g_pos : 0 < g := by linarith
  have g_ne : g ≠ 0 := ne_of_gt g_pos
  let A : ℝ := ((m : ℝ) + 1) * (1 - g⁻¹)
  let p : ℕ → ℝ := fun k =>
    if k = 0 then 1 - ((m : ℝ) + 1) * g⁻¹ else A * (g⁻¹) ^ k
  have ratio := SimplicialGrowth.tendsto_shiftedRatio E g c g_ne (ne_of_gt c_pos) normalized
  have denom : ∀ᶠ n in atTop, E n ≠ 0 :=
    (normalized.eventually_ne (ne_of_gt c_pos)).mono fun n h eq => h (by simp [eq])
  refine ⟨p, ?_, A, ?_, ?_⟩
  · intro k
    rcases k with _ | k
    · have unit : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have step := unit.sub ((ratio 1).const_mul ((m : ℝ) + 1))
      change Tendsto (fun n => D 0 n / E n) atTop (𝓝 (1 - ((m : ℝ) + 1) * g⁻¹))
      simp only [pow_one] at step
      apply step.congr'
      filter_upwards [zero_count, denom] with n eq nonzero
      rw [eq, sub_div, div_self nonzero, mul_div_assoc]
    · let j := k + 1
      have j_pos : 0 < j := Nat.succ_pos _
      have step := ((ratio j).sub (ratio (j + 1))).const_mul ((m : ℝ) + 1)
      have limit_eq : ((m : ℝ) + 1) * ((g⁻¹) ^ j - (g⁻¹) ^ (j + 1)) =
          A * (g⁻¹) ^ j := by
        rw [pow_succ]
        dsimp [A]
        ring
      rw [limit_eq] at step
      change Tendsto (fun n => D j n / E n) atTop (𝓝 (p j))
      rw [show p j = A * (g⁻¹) ^ j by simp [p, Nat.ne_of_gt j_pos]]
      apply step.congr'
      filter_upwards [pos_count j j_pos] with n eq
      rw [eq, mul_div_assoc, sub_div]
  · have h : g⁻¹ < 1 := by simpa using (inv_lt_one_of_one_lt₀ g_one)
    dsimp [A]
    positivity
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k h
    have k_ne : k ≠ 0 := by omega
    have power_ne : g ^ k ≠ 0 := pow_ne_zero _ g_ne
    simp only [p, k_ne, ↓reduceIte, inv_pow]
    rw [mul_assoc, inv_mul_cancel₀ power_ne, mul_one]


def SimplicialGrowth.degreeClass {V : Type} [DecidableEq V] (m k : ℕ)
    (population graph : Finset (Finset V)) : Finset (Finset V) :=
  population.filter (fun face => face.card = m ∧ (SimplicialGrowth.cofaces graph face).card = k)

theorem SimplicialGrowth.oldDegreeClass {V : Type} [DecidableEq V] (m : ℕ) (root : V)
    (fresh : ℕ → Finset V → V) (injective : Function.Injective (Function.uncurry fresh))
    (not_root : ∀ s σ, fresh s σ ≠ root) (n k : ℕ) :
    SimplicialGrowth.degreeClass m k (SimplicialGrowth.generation m root fresh n)
      (SimplicialGrowth.generation m root fresh (n + 1)) =
      if k = 0 then ∅ else SimplicialGrowth.degreeClass m (k - 1)
        (SimplicialGrowth.generation m root fresh n)
        (SimplicialGrowth.generation m root fresh n) := by
  by_cases zero : k = 0
  · subst k
    simp only [↓reduceIte]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro face h
    have member := Finset.mem_filter.mp h
    have grew := SimplicialGrowth.coface_count_succ m root fresh injective not_root n
      member.1 member.2.1
    omega
  · rw [ite_eq_right zero]
    ext face
    simp only [SimplicialGrowth.degreeClass, Finset.mem_filter]
    constructor
    · rintro ⟨member, size, count⟩
      have grew := SimplicialGrowth.coface_count_succ m root fresh injective not_root n
        member size
      exact ⟨member, size, by omega⟩
    · rintro ⟨member, size, count⟩
      have grew := SimplicialGrowth.coface_count_succ m root fresh injective not_root n
        member size
      exact ⟨member, size, by omega⟩

theorem SimplicialGrowth.degreeClass_step_card {V : Type} [DecidableEq V] (m : ℕ) (root : V)
    (fresh : ℕ → Finset V → V) (injective : Function.Injective (Function.uncurry fresh))
    (not_root : ∀ s σ, fresh s σ ≠ root) (n k : ℕ) :
    let old := SimplicialGrowth.generation m root fresh n
    let next := SimplicialGrowth.generation m root fresh (n + 1)
    let newborn := SimplicialGrowth.newFaces m old (fresh (n + 1))
    (SimplicialGrowth.degreeClass m k next next).card =
      (if k = 0 then 0 else (SimplicialGrowth.degreeClass m (k - 1) old old).card) +
      (SimplicialGrowth.degreeClass m k newborn next).card := by
  dsimp only
  let old := SimplicialGrowth.generation m root fresh n
  let next := SimplicialGrowth.generation m root fresh (n + 1)
  let newborn := SimplicialGrowth.newFaces m old (fresh (n + 1))
  have split :
      SimplicialGrowth.degreeClass m k next next =
        SimplicialGrowth.degreeClass m k old next ∪ SimplicialGrowth.degreeClass m k newborn next := by
    apply Finset.filter_union
  have disj : Disjoint (SimplicialGrowth.degreeClass m k old next)
      (SimplicialGrowth.degreeClass m k newborn next) := by
    rw [Finset.disjoint_left]
    intro face old_mem new_mem
    have is_old : face ∈ old := (Finset.mem_filter.mp old_mem).1
    obtain ⟨parent, _, _, child, _, rfl⟩ :=
      SimplicialGrowth.mem_newFaces.mp (Finset.mem_filter.mp new_mem).1
    exact SimplicialGrowth.fresh_not_mem m root fresh injective not_root n is_old parent
      (Finset.mem_insert_self _ _)
  rw [split, Finset.card_union_of_disjoint disj,
    SimplicialGrowth.oldDegreeClass m root fresh injective not_root n k]
  split <;> simp [old, next, newborn]

theorem SimplicialGrowth.mem_newbornDegreeClass {V : Type} [DecidableEq V] (m : ℕ)
    (root : V) (fresh : ℕ → Finset V → V)
    (injective : Function.Injective (Function.uncurry fresh))
    (not_root : ∀ s σ, fresh s σ ≠ root) (n k : ℕ) {face : Finset V} :
    let old := SimplicialGrowth.generation m root fresh n
    let next := SimplicialGrowth.generation m root fresh (n + 1)
    face ∈ SimplicialGrowth.degreeClass m k (SimplicialGrowth.newFaces m old (fresh (n + 1))) next ↔
      face.card = m ∧ ∃ parent ∈ old, parent.card ≤ m ∧
        (if parent.card = m then 1 else 0) = k ∧
        ∃ child ⊆ parent, insert (fresh (n + 1) parent) child = face := by
  dsimp only
  simp only [SimplicialGrowth.degreeClass, Finset.mem_filter]
  constructor
  · rintro ⟨new_mem, size, degree⟩
    obtain ⟨parent, parent_mem, parent_size, child, child_sub, rfl⟩ :=
      SimplicialGrowth.mem_newFaces.mp new_mem
    have newborn := SimplicialGrowth.newbornCofaces m root fresh injective not_root n
      parent_mem parent_size child_sub size
    rw [newborn] at degree
    refine ⟨size, parent, parent_mem, parent_size, ?_, child, child_sub, rfl⟩
    by_cases parent_eq : parent.card = m <;> simpa [parent_eq] using degree
  · rintro ⟨size, parent, parent_mem, parent_size, degree, child, child_sub, rfl⟩
    refine ⟨SimplicialGrowth.mem_newFaces.mpr
      ⟨parent, parent_mem, parent_size, child, child_sub, rfl⟩, size, ?_⟩
    rw [SimplicialGrowth.newbornCofaces m root fresh injective not_root n
      parent_mem parent_size child_sub size]
    by_cases parent_eq : parent.card = m <;> simpa [parent_eq] using degree

theorem SimplicialGrowth.degree_count_shift {V : Type} [DecidableEq V] (m : ℕ) (root : V)
    (fresh : ℕ → Finset V → V) (injective : Function.Injective (Function.uncurry fresh))
    (not_root : ∀ s σ, fresh s σ ≠ root) (n k : ℕ) :
    let old := SimplicialGrowth.generation m root fresh n
    let next := SimplicialGrowth.generation m root fresh (n + 1)
    (SimplicialGrowth.degreeClass m (k + 2) next next).card =
      (SimplicialGrowth.degreeClass m (k + 1) old old).card := by
  dsimp only
  rw [SimplicialGrowth.degreeClass_step_card m root fresh injective not_root n (k + 2)]
  have born_empty :
      SimplicialGrowth.degreeClass m (k + 2)
        (SimplicialGrowth.newFaces m (SimplicialGrowth.generation m root fresh n) (fresh (n + 1)))
        (SimplicialGrowth.generation m root fresh (n + 1)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro face member
    obtain ⟨_, parent, _, _, degree, _⟩ :=
      (SimplicialGrowth.mem_newbornDegreeClass m root fresh injective not_root n (k + 2)).mp member
    split at degree <;> omega
  simp [born_empty]


theorem SimplicialGrowth.newbornDegreeOne_card {V : Type} [DecidableEq V] (m : ℕ)
    (m_pos : 1 ≤ m) (root : V) (fresh : ℕ → Finset V → V)
    (injective : Function.Injective (Function.uncurry fresh))
    (not_root : ∀ s σ, fresh s σ ≠ root) (n : ℕ) :
    let old := SimplicialGrowth.generation m root fresh n
    let next := SimplicialGrowth.generation m root fresh (n + 1)
    (SimplicialGrowth.degreeClass m 1 (SimplicialGrowth.newFaces m old (fresh (n + 1))) next).card =
      m * (old.filter (fun face => face.card = m)).card := by
  dsimp only
  let old := SimplicialGrowth.generation m root fresh n
  let next := SimplicialGrowth.generation m root fresh (n + 1)
  let parents := old.filter (fun parent => parent.card = m)
  let children (parent : Finset V) := (parent.powersetCard (m - 1)).image
    (fun child => insert (fresh (n + 1) parent) child)
  have eq :
      SimplicialGrowth.degreeClass m 1 (SimplicialGrowth.newFaces m old (fresh (n + 1))) next =
        parents.biUnion children := by
    ext face
    have characterization := SimplicialGrowth.mem_newbornDegreeClass m root fresh injective
      not_root n 1 (face := face)
    dsimp only at characterization
    rw [characterization]
    constructor
    · rintro ⟨size, parent, old_mem, _, degree, child, child_sub, rfl⟩
      have parent_eq : parent.card = m := by
        split at degree <;> omega
      have outside : fresh (n + 1) parent ∉ child :=
        fun h => SimplicialGrowth.fresh_not_mem m root fresh injective not_root n old_mem parent
          (child_sub h)
      rw [Finset.card_insert_of_notMem outside] at size
      exact Finset.mem_biUnion.mpr ⟨parent, Finset.mem_filter.mpr ⟨old_mem, parent_eq⟩,
        Finset.mem_image.mpr ⟨child, Finset.mem_powersetCard.mpr ⟨child_sub, by omega⟩, rfl⟩⟩
    · intro member
      obtain ⟨parent, parent_mem, child_mem⟩ := Finset.mem_biUnion.mp member
      obtain ⟨old_mem, parent_eq⟩ := Finset.mem_filter.mp parent_mem
      obtain ⟨child, child_pow, rfl⟩ := Finset.mem_image.mp child_mem
      obtain ⟨child_sub, child_size⟩ := Finset.mem_powersetCard.mp child_pow
      have outside : fresh (n + 1) parent ∉ child :=
        fun h => SimplicialGrowth.fresh_not_mem m root fresh injective not_root n old_mem parent
          (child_sub h)
      refine ⟨?_, parent, old_mem, parent_eq.le, by simp [parent_eq], child, child_sub, rfl⟩
      rw [Finset.card_insert_of_notMem outside, child_size]
      omega
  change _ = m * parents.card
  rw [eq, Finset.card_biUnion]
  · calc
      (∑ parent ∈ parents, (children parent).card) = ∑ _parent ∈ parents, m := by
        apply Finset.sum_congr rfl
        intro parent member
        obtain ⟨old_mem, parent_eq⟩ := Finset.mem_filter.mp member
        have outside := SimplicialGrowth.fresh_not_mem m root fresh injective not_root n old_mem parent
        unfold children
        rw [Finset.card_image_of_injOn, Finset.card_powersetCard, parent_eq]
        · have m_eq : m - 1 + 1 = m := by omega
          conv_lhs => lhs; rw [← m_eq]
          exact (Nat.choose_succ_self_right (m - 1)).trans m_eq
        · intro a ha b hb insert_eq
          have not_a : fresh (n + 1) parent ∉ a :=
            fun h => outside ((Finset.mem_powersetCard.mp ha).1 h)
          have not_b : fresh (n + 1) parent ∉ b :=
            fun h => outside ((Finset.mem_powersetCard.mp hb).1 h)
          simpa only [Finset.erase_insert not_a, Finset.erase_insert not_b]
            using congrArg (fun s => s.erase (fresh (n + 1) parent)) insert_eq
      _ = _ := by simp [Nat.mul_comm]
  · intro a ha b hb neq
    change Disjoint (children a) (children b)
    rw [Finset.disjoint_left]
    intro face mem_a mem_b
    change a ∈ parents at ha
    change b ∈ parents at hb
    have a_old := (Finset.mem_filter.mp ha).1
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp mem_a
    obtain ⟨y, _, y_eq⟩ := Finset.mem_image.mp mem_b
    have contains : fresh (n + 1) b ∈ insert (fresh (n + 1) a) x :=
      y_eq ▸ Finset.mem_insert_self _ _
    exact neq (SimplicialGrowth.distinctStepLabels m root fresh injective not_root n
      (Finset.mem_powersetCard.mp hx).1 a_old contains)


theorem SimplicialGrowth.degree_count_initial {V : Type} [DecidableEq V] (m : ℕ)
    (m_pos : 1 ≤ m) (root : V) (fresh : ℕ → Finset V → V)
    (injective : Function.Injective (Function.uncurry fresh))
    (not_root : ∀ s σ, fresh s σ ≠ root) (n : ℕ) :
    let E := fun j => ((SimplicialGrowth.generation m root fresh j).filter
      (fun face => face.card = m)).card
    let D := fun k j => (SimplicialGrowth.degreeClass m k
      (SimplicialGrowth.generation m root fresh j)
      (SimplicialGrowth.generation m root fresh j)).card
    D 0 (n + 1) + (m + 1) * E n = E (n + 1) ∧
      D 1 (n + 1) = D 0 n + m * E n := by
  let old := SimplicialGrowth.generation m root fresh n
  let next := SimplicialGrowth.generation m root fresh (n + 1)
  let latest := SimplicialGrowth.newFaces m old (fresh (n + 1))
  let births := latest.filter (fun face => face.card = m)
  let zeros := SimplicialGrowth.degreeClass m 0 latest next
  let ones := SimplicialGrowth.degreeClass m 1 latest next
  have births_decomp : births = zeros ∪ ones := by
    ext face
    constructor
    · intro h
      obtain ⟨mem_latest, size⟩ := Finset.mem_filter.mp h
      obtain ⟨parent, parent_mem, parent_size, child, child_sub, rfl⟩ :=
        SimplicialGrowth.mem_newFaces.mp mem_latest
      have born := SimplicialGrowth.newbornCofaces m root fresh injective not_root n
        parent_mem parent_size child_sub size
      by_cases heq : parent.card = m
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨mem_latest, size, by rw [born]; simp [heq]⟩
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨mem_latest, size, by rw [born]; simp [heq]⟩
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
          (Finset.mem_filter.mp h).2.1⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
          (Finset.mem_filter.mp h).2.1⟩
  have birth_partition : births.card = zeros.card + ones.card := by
    rw [births_decomp, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro face z o
    have hz := (Finset.mem_filter.mp z).2.2
    have ho := (Finset.mem_filter.mp o).2.2
    omega
  have rank_count : (next.filter (fun face => face.card = m)).card =
      (old.filter (fun face => face.card = m)).card + births.card := by
    have next_assembled : next = old ∪ latest := rfl
    rw [next_assembled, Finset.filter_union, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro face old_mem latest_mem
    have in_old : face ∈ old := (Finset.mem_filter.mp old_mem).1
    obtain ⟨parent, _, _, child, _, rfl⟩ :=
      SimplicialGrowth.mem_newFaces.mp (Finset.mem_filter.mp latest_mem).1
    exact SimplicialGrowth.fresh_not_mem m root fresh injective not_root n in_old parent
      (Finset.mem_insert_self _ _)
  have zero_step : (SimplicialGrowth.degreeClass m 0 next next).card = zeros.card := by
    have h := SimplicialGrowth.degreeClass_step_card m root fresh injective not_root n 0
    simpa [latest, old, next, zeros] using h
  have one_step : (SimplicialGrowth.degreeClass m 1 next next).card =
      (SimplicialGrowth.degreeClass m 0 old old).card + ones.card := by
    have h := SimplicialGrowth.degreeClass_step_card m root fresh injective not_root n 1
    simpa [latest, old, next, ones] using h
  have ones_count : ones.card = m * (old.filter (fun face => face.card = m)).card :=
    SimplicialGrowth.newbornDegreeOne_card m m_pos root fresh injective not_root n
  constructor
  · change (SimplicialGrowth.degreeClass m 0 next next).card +
      (m + 1) * (old.filter (fun face => face.card = m)).card =
        (next.filter (fun face => face.card = m)).card
    rw [zero_step, rank_count, birth_partition, ones_count, Nat.add_mul, Nat.one_mul]
    omega
  · exact one_step.trans (by rw [ones_count])


theorem SimplicialGrowth.limiting_mass_for_generation {V : Type} [DecidableEq V]
    (m : ℕ) (m_pos : 1 ≤ m) (root : V) (fresh : ℕ → Finset V → V)
    (injective : Function.Injective (Function.uncurry fresh))
    (not_root : ∀ s σ, fresh s σ ≠ root) (g c : ℝ) (g_one : 1 < g) (c_pos : 0 < c) :
    let E := fun j => ((SimplicialGrowth.generation m root fresh j).filter
      (fun face => face.card = m)).card
    let D := fun k j => (SimplicialGrowth.degreeClass m k
      (SimplicialGrowth.generation m root fresh j)
      (SimplicialGrowth.generation m root fresh j)).card
    Tendsto (fun n => (E n : ℝ) / g ^ n) atTop (𝓝 c) →
      ∃ p : ℕ → ℝ,
        (∀ k : ℕ, Tendsto (fun n => (D k n : ℝ) / (E n : ℝ)) atTop (𝓝 (p k))) ∧
        ∃ A : ℝ, 0 < A ∧ Tendsto (fun k : ℕ => p k * g ^ k) atTop (𝓝 A) := by
  intro E D normalized
  have initial (n : ℕ) := SimplicialGrowth.degree_count_initial m m_pos root fresh injective
    not_root n
  change (∀ n, D 0 (n + 1) + (m + 1) * E n = E (n + 1) ∧
    D 1 (n + 1) = D 0 n + m * E n) at initial
  have shift (n k : ℕ) : D (k + 2) (n + 1) = D (k + 1) n :=
    SimplicialGrowth.degree_count_shift m root fresh injective not_root n k
  have exact_pos (k : ℕ) (_ : 0 < k) (n : ℕ) :
      D k (n + k + 1) + (m + 1) * E n = (m + 1) * E (n + 1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · have zero_count := (initial n).1
        have one_count := (initial (n + 1)).2
        change D 1 (n + 1 + 1) + (m + 1) * E n = (m + 1) * E (n + 1)
        rw [one_count]
        simp only [Nat.add_mul, Nat.one_mul] at zero_count ⊢
        omega
      · change D (k + 2) (n + (k + 2) + 1) + (m + 1) * E n = _
        rw [shift (n + (k + 2)) k]
        have offset : n + (k + 2) = n + (k + 1) + 1 := by omega
        rw [offset]
        exact ih (by omega)
  apply SimplicialGrowth.limiting_mass (fun n => (E n : ℝ)) (fun k n => (D k n : ℝ))
    g c m g_one c_pos normalized
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    have count := (initial t).1
    have eq : 1 + t = t + 1 := by omega
    rw [eq, Nat.add_sub_cancel]
    have cast_count := congrArg (fun value : ℕ => (value : ℝ)) count
    push_cast at cast_count
    linarith
  · intro k k_pos
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    have eq : k + 1 + t = t + k + 1 := by omega
    rw [eq, show t + k + 1 - k = t + 1 by omega,
      show t + k + 1 - (k + 1) = t by omega]
    have cast_count := congrArg (fun value : ℕ => (value : ℝ)) (exact_pos k k_pos t)
    push_cast at cast_count
    rw [mul_sub]
    linarith


theorem SimplicialGrowth.nonempty_face {V : Type} [DecidableEq V] (m : ℕ) (root : V)
    (fresh : ℕ → Finset V → V) (n : ℕ) :
    ∀ face ∈ SimplicialGrowth.generation m root fresh n, face.Nonempty := by
  induction n with
  | zero =>
    intro face h
    change face ∈ ({{root}} : Finset (Finset V)) at h
    rw [Finset.mem_singleton.mp h]
    exact ⟨root, Finset.mem_singleton_self _⟩
  | succ n ih =>
    intro face h
    change face ∈ SimplicialGrowth.generation m root fresh n ∪
      SimplicialGrowth.newFaces m (SimplicialGrowth.generation m root fresh n)
        (fresh (n + 1)) at h
    rcases Finset.mem_union.mp h with old | latest
    · exact ih face old
    · obtain ⟨parent, _, _, child, _, rfl⟩ := SimplicialGrowth.mem_newFaces.mp latest
      exact ⟨fresh (n + 1) parent, Finset.mem_insert_self _ _⟩

def SimplicialGrowth.matrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (if i = j then 1 else 0) + (Nat.choose (j.val + 1) i.val : ℝ)

def SimplicialGrowth.rankVector {V : Type} [DecidableEq V] (m : ℕ)
    (root : V) (fresh : ℕ → Finset V → V) (n : ℕ) : Fin m → ℝ :=
  fun i => (((SimplicialGrowth.generation m root fresh n).filter
    (fun face => face.card = i.val + 1)).card : ℝ)

theorem SimplicialGrowth.rank_matrix_step {V : Type} [DecidableEq V] (m : ℕ)
    (root : V) (fresh : ℕ → Finset V → V) (injective : Function.Injective (Function.uncurry fresh))
    (not_root : ∀ s σ, fresh s σ ≠ root) (n : ℕ) :
    SimplicialGrowth.rankVector m root fresh (n + 1) =
      (SimplicialGrowth.matrix m).mulVec (SimplicialGrowth.rankVector m root fresh n) := by
  funext i
  let old := SimplicialGrowth.generation m root fresh n
  let parents := old.filter (fun face => face.card ≤ m)
  let rank (face : Finset V) := face.card - 1
  have ranks_hit : ∀ face ∈ parents, rank face ∈ Finset.range m := by
    intro face h
    obtain ⟨old_mem, size⟩ := Finset.mem_filter.mp h
    have nonempty := SimplicialGrowth.nonempty_face m root fresh n face old_mem
    have positive := Finset.card_pos.mpr nonempty
    apply Finset.mem_range.mpr
    dsimp [rank]
    omega
  have grouped :
      (∑ face ∈ parents, (face.card.choose i.val : ℝ)) =
      ∑ j ∈ Finset.range m, (Nat.choose (j + 1) i.val : ℝ) *
        ((old.filter (fun face => face.card = j + 1)).card : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to ranks_hit (fun face => (face.card.choose i.val : ℝ))]
    apply Finset.sum_congr rfl
    intro j j_mem
    have group_eq : parents.filter (fun face => rank face = j) =
        old.filter (fun face => face.card = j + 1) := by
      ext face
      simp only [parents, Finset.mem_filter, rank]
      constructor
      · rintro ⟨⟨old_mem, le⟩, h⟩
        have positive := Finset.card_pos.mpr
          (SimplicialGrowth.nonempty_face m root fresh n face old_mem)
        exact ⟨old_mem, by omega⟩
      · rintro ⟨old_mem, h⟩
        have j_lt := Finset.mem_range.mp j_mem
        exact ⟨⟨old_mem, by omega⟩, by omega⟩
    rw [group_eq]
    calc
      _ = ∑ _face ∈ old.filter (fun face => face.card = j + 1),
          (Nat.choose (j + 1) i.val : ℝ) := by
        apply Finset.sum_congr rfl
        intro face member
        rw [(Finset.mem_filter.mp member).2]
      _ = _ := by simp [mul_comm]
  have from_births := congrArg (fun count : ℕ => (count : ℝ))
    (SimplicialGrowth.face_count_succ m root fresh injective not_root n i.val)
  push_cast at from_births
  change SimplicialGrowth.rankVector m root fresh (n + 1) i =
    SimplicialGrowth.rankVector m root fresh n i + _ at from_births
  rw [from_births, grouped]
  unfold SimplicialGrowth.matrix Matrix.mulVec
  simp only [dotProduct, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun j =>
    (Nat.choose (j + 1) i.val : ℝ) *
      ((old.filter (fun face => face.card = j + 1)).card : ℝ)) m).symm

theorem SimplicialGrowth.matrix_primitive (m : ℕ) (m_pos : 1 ≤ m) :
    (SimplicialGrowth.matrix m).IsPrimitive := by
  let B := SimplicialGrowth.matrix m
  have nonneg (i j : Fin m) : 0 ≤ B i j := by
    change 0 ≤ (if i = j then (1 : ℝ) else 0) + ↑((j.val + 1).choose i.val)
    positivity
  have power_nonneg (t : ℕ) (i j : Fin m) : 0 ≤ (B ^ t) i j := by
    induction t generalizing i j with
    | zero => simp [Matrix.one_apply]; split <;> norm_num
    | succ t ih =>
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (nonneg i a) (ih a j)
  have positive_rank (t : ℕ) (i j : Fin m) (hi : i.val ≤ t) :
      0 < (B ^ (t + 1)) i j := by
    induction t generalizing i j with
    | zero =>
      have iz : i.val = 0 := by omega
      rw [Nat.zero_add, pow_one]
      change 0 < (if i = j then (1 : ℝ) else 0) + ↑((j.val + 1).choose i.val)
      rw [iz, Nat.choose_zero_right, Nat.cast_one]
      positivity
    | succ t ih =>
      let previous : Fin m := ⟨i.val - 1, by omega⟩
      have previous_le : previous.val ≤ t := by dsimp [previous]; omega
      have edge : 0 < B i previous := by
        change 0 < (if i = previous then (1 : ℝ) else 0) +
          ↑((previous.val + 1).choose i.val)
        have choose_pos : 0 < (previous.val + 1).choose i.val := by
          apply Nat.choose_pos
          dsimp [previous]
          omega
        positivity
      rw [pow_succ', Matrix.mul_apply]
      exact (mul_pos edge (ih previous j previous_le)).trans_le
        (Finset.single_le_sum (fun a _ => mul_nonneg (nonneg i a) (power_nonneg _ a j))
          (Finset.mem_univ previous))
  refine ⟨nonneg, m, m_pos, ?_⟩
  intro i j
  have bound : i.val ≤ m - 1 := by omega
  simpa only [Nat.sub_add_cancel m_pos] using positive_rank (m - 1) i j bound


open Filter Finset
open scoped Topology

theorem SimplicialAveraging.between {I : Type} [Fintype I]
    (weights values : I → ℝ) (weight_nonneg : ∀ j, 0 ≤ weights j)
    (total lower upper : ℝ) (mass : ∑ j, weights j = total)
    (bound : ∀ j, lower ≤ values j ∧ values j ≤ upper) :
    total * lower ≤ ∑ j, weights j * values j ∧
      ∑ j, weights j * values j ≤ total * upper := by
  constructor
  · rw [← mass, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i).1 (weight_nonneg i)
  · rw [← mass, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i).2 (weight_nonneg i)

theorem SimplicialAveraging.converges {I : Type} [Fintype I] [DecidableEq I]
    (x : ℕ → I → ℝ) (P R : Matrix I I ℝ) (anchor : I) (step : ℕ)
    (hP : ∀ i j, 0 ≤ P i j) (Psum : ∀ i, ∑ j, P i j = 1)
    (hR : ∀ i j, 0 ≤ R i j) (Rsum : ∀ i, ∑ j, R i j = 1)
    (epsilon : ℝ) (eps_pos : 0 < epsilon) (R_anchor : ∀ i, epsilon ≤ R i anchor)
    (one_step : ∀ n, x (n + 1) = P.mulVec (x n))
    (long_step : ∀ n, x (n + step) = R.mulVec (x n))
    (eventual_pos : ∀ i, 0 < x step i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, Tendsto (fun n => x n i) atTop (𝓝 c) := by
  let values (n : ℕ) := Finset.univ.image (x n)
  have nonempty (n : ℕ) : (values n).Nonempty :=
    ⟨x n anchor, Finset.mem_image.mpr ⟨anchor, Finset.mem_univ _, rfl⟩⟩
  let lower (n : ℕ) := (values n).min' (nonempty n)
  let upper (n : ℕ) := (values n).max' (nonempty n)
  have member (n : ℕ) (j : I) : x n j ∈ values n :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have bounds (n : ℕ) (j : I) : lower n ≤ x n j ∧ x n j ≤ upper n :=
    ⟨Finset.min'_le _ _ (member n j), Finset.le_max' _ _ (member n j)⟩
  have low_mem (n : ℕ) : lower n ∈ values n := Finset.min'_mem _ _
  have high_mem (n : ℕ) : upper n ∈ values n := Finset.max'_mem _ _
  have low_ext (n : ℕ) {r : ℝ} (h : ∀ j, r ≤ x n j) : r ≤ lower n := by
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp (low_mem n)
    rw [← eq]
    exact h j
  have high_ext (n : ℕ) {r : ℝ} (h : ∀ j, x n j ≤ r) : upper n ≤ r := by
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp (high_mem n)
    rw [← eq]
    exact h j
  have step_bounds (n : ℕ) (i : I) : lower n ≤ x (n + 1) i ∧ x (n + 1) i ≤ upper n := by
    simpa only [one_step n, Matrix.mulVec, dotProduct, one_mul] using
      SimplicialAveraging.between (P i) (x n) (hP i) 1 (lower n) (upper n) (Psum i) (bounds n)
  have mono : Monotone lower :=
    monotone_nat_of_le_succ fun n => low_ext (n + 1) fun i => (step_bounds n i).1
  have anti : Antitone upper :=
    antitone_nat_of_succ_le fun n => high_ext (n + 1) fun i => (step_bounds n i).2
  have lower_upper (n : ℕ) : lower n ≤ upper n :=
    (bounds n anchor).1.trans (bounds n anchor).2
  have lower_bdd : BddAbove (Set.range lower) :=
    ⟨upper 0, by rintro _ ⟨n, rfl⟩; exact (lower_upper n).trans (anti (Nat.zero_le n))⟩
  have upper_bdd : BddBelow (Set.range upper) :=
    ⟨lower 0, by rintro _ ⟨n, rfl⟩; exact (mono (Nat.zero_le n)).trans (lower_upper n)⟩
  have low_limit := tendsto_atTop_ciSup mono lower_bdd
  have high_limit := tendsto_atTop_ciInf anti upper_bdd
  let residual (i j : I) := R i j - if j = anchor then epsilon else 0
  have res_nonneg (i j : I) : 0 ≤ residual i j := by
    by_cases h : j = anchor
    · subst j
      simpa only [residual, ↓reduceIte, sub_nonneg] using R_anchor i
    · simpa only [residual, h, ↓reduceIte, sub_zero] using hR i j
  have res_sum (i : I) : ∑ j, residual i j = 1 - epsilon := by
    simp only [residual, Finset.sum_sub_distrib, Rsum, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have row_split (n : ℕ) (i : I) :
      x (n + step) i = epsilon * x n anchor + ∑ j, residual i j * x n j := by
    rw [long_step n]
    simp only [Matrix.mulVec, dotProduct, residual, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have gap_contract (n : ℕ) :
      upper (n + step) - lower (n + step) ≤ (1 - epsilon) * (upper n - lower n) := by
    have at_least : epsilon * x n anchor + (1 - epsilon) * lower n ≤ lower (n + step) := by
      apply low_ext
      intro i
      rw [row_split n i]
      exact add_le_add_right
        (SimplicialAveraging.between (residual i) (x n) (res_nonneg i) _ _ _ (res_sum i)
          (bounds n)).1 _
    have at_most : upper (n + step) ≤ epsilon * x n anchor + (1 - epsilon) * upper n := by
      apply high_ext
      intro i
      rw [row_split n i]
      exact add_le_add_right
        (SimplicialAveraging.between (residual i) (x n) (res_nonneg i) _ _ _ (res_sum i)
          (bounds n)).2 _
    rw [mul_sub]
    linarith
  have gap_limit := high_limit.sub low_limit
  have gap_nonneg : (0 : ℝ) ≤ (⨅ n, upper n) - ⨆ n, lower n :=
    ge_of_tendsto' gap_limit fun n => sub_nonneg.mpr (lower_upper n)
  have gap_le := le_of_tendsto_of_tendsto'
    (gap_limit.comp (tendsto_add_atTop_nat step)) (gap_limit.const_mul (1 - epsilon)) gap_contract
  have limits_eq : (⨅ n, upper n) = ⨆ n, lower n := by
    by_contra neq
    have gap_pos : 0 < (⨅ n, upper n) - ⨆ n, lower n := by
      exact lt_of_le_of_ne gap_nonneg (by
        intro hz
        exact neq (sub_eq_zero.mp hz.symm))
    have product_pos := mul_pos eps_pos gap_pos
    nlinarith
  refine ⟨⨆ n, lower n, ?_, ?_⟩
  · have positive : 0 < lower step := by
      obtain ⟨i, _, eq⟩ := Finset.mem_image.mp (low_mem step)
      rw [← eq]
      exact eventual_pos i
    exact positive.trans_le (le_ciSup lower_bdd step)
  · intro i
    rw [limits_eq] at high_limit
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le low_limit high_limit
      (fun n => (bounds n i).1) (fun n => (bounds n i).2)


theorem SimplicialAveraging.normalized_converges {I : Type} [Fintype I] [DecidableEq I]
    (z : ℕ → I → ℝ) (B : Matrix I I ℝ) (v : I → ℝ) (g : ℝ)
    (g_pos : 0 < g) (v_pos : ∀ i, 0 < v i)
    (eigen : B.mulVec v = g • v)
    (nonneg : ∀ i j, 0 ≤ B i j) (d : ℕ) (B_pow_pos : ∀ i j, 0 < (B ^ d) i j)
    (anchor : I) (z_nonneg : ∀ i, 0 ≤ z 0 i) (z_pos : 0 < z 0 anchor)
    (recurrence : ∀ n, z (n + 1) = B.mulVec (z n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, Tendsto (fun n => z n i / g ^ n) atTop (𝓝 (c * v i)) := by
  let P : Matrix I I ℝ := fun i j => B i j * v j / (g * v i)
  let x (n : ℕ) (i : I) := z n i / (g ^ n * v i)
  have P_nonneg (i j : I) : 0 ≤ P i j :=
    div_nonneg (mul_nonneg (nonneg i j) (v_pos j).le) (mul_pos g_pos (v_pos i)).le
  have P_row (i : I) : ∑ j, P i j = 1 := by
    simp only [P, ← Finset.sum_div]
    have row := congrFun eigen i
    change ∑ j, B i j * v j = g * v i at row
    rw [row, div_self (ne_of_gt (mul_pos g_pos (v_pos i)))]
  have transition (n : ℕ) : x (n + 1) = P.mulVec (x n) := by
    funext i
    change z (n + 1) i / (g ^ (n + 1) * v i) =
      ∑ j, (B i j * v j / (g * v i)) * (z n j / (g ^ n * v j))
    rw [recurrence n]
    change (∑ j, B i j * z n j) / (g ^ (n + 1) * v i) = _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    field_simp [ne_of_gt g_pos, ne_of_gt (v_pos i), ne_of_gt (v_pos j)]
  have P_pow (n : ℕ) (i j : I) : (P ^ n) i j =
      (B ^ n) i j * v j / (g ^ n * v i) := by
    induction n generalizing i j with
    | zero =>
      simp only [pow_zero, Matrix.one_apply, one_mul]
      by_cases ij : i = j
      · subst j
        simp [ne_of_gt (v_pos i)]
      · simp [ij]
    | succ n ih =>
      rw [pow_succ', pow_succ' B, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul,
        Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [ih k j, pow_succ']
      change (B i k * v k / (g * v i)) * ((B ^ n) k j * v j / (g ^ n * v k)) = _
      field_simp [ne_of_gt g_pos, ne_of_gt (v_pos i), ne_of_gt (v_pos k)]
  have long_transition (n t : ℕ) : x (n + t) = (P ^ t).mulVec (x n) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show n + (t + 1) = (n + t) + 1 by omega, transition (n + t), ih,
        Matrix.mulVec_mulVec, pow_succ']
  have pow_row (t : ℕ) (i : I) : ∑ j, (P ^ t) i j = 1 := by
    induction t generalizing i with
    | zero => simp [Matrix.one_apply]
    | succ t ih =>
      calc
        ∑ j, (P ^ (t + 1)) i j = ∑ j, ∑ k, P i k * (P ^ t) k j := by
          simp only [pow_succ', Matrix.mul_apply]
        _ = ∑ k, P i k * ∑ j, (P ^ t) k j := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
        _ = 1 := by simp only [ih, mul_one, P_row]
  have at_d_pos (i j : I) : 0 < (P ^ d) i j := by
    rw [P_pow]
    exact div_pos (mul_pos (B_pow_pos i j) (v_pos j)) (mul_pos (pow_pos g_pos _) (v_pos i))
  have initial_nonneg (i : I) : 0 ≤ x 0 i := by
    exact div_nonneg (z_nonneg i) (mul_pos (pow_pos g_pos _) (v_pos i)).le
  have initial_pos : 0 < x 0 anchor := by
    exact div_pos z_pos (mul_pos (pow_pos g_pos _) (v_pos anchor))
  have after_pos (i : I) : 0 < x d i := by
    rw [← Nat.zero_add d, long_transition 0 d]
    change 0 < ∑ j, (P ^ d) i j * x 0 j
    exact (mul_pos (at_d_pos i anchor) initial_pos).trans_le
      (Finset.single_le_sum (fun j _ => mul_nonneg (at_d_pos i j).le (initial_nonneg j))
        (Finset.mem_univ anchor))
  let column := Finset.univ.image (fun i => (P ^ d) i anchor)
  have column_ne : column.Nonempty :=
    ⟨(P ^ d) anchor anchor, Finset.mem_image.mpr ⟨anchor, Finset.mem_univ _, rfl⟩⟩
  let epsilon := column.min' column_ne
  have eps_pos : 0 < epsilon := by
    obtain ⟨i, _, eq⟩ := Finset.mem_image.mp (Finset.min'_mem column column_ne)
    change 0 < column.min' column_ne
    rw [← eq]
    exact at_d_pos i anchor
  have eps_le (i : I) : epsilon ≤ (P ^ d) i anchor :=
    Finset.min'_le column _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  obtain ⟨c, c_pos, c_lim⟩ :=
    SimplicialAveraging.converges x P (P ^ d) anchor d P_nonneg P_row
      (fun i j => (at_d_pos i j).le) (pow_row d) epsilon eps_pos eps_le
      transition (fun n => long_transition n d) after_pos
  refine ⟨c, c_pos, fun i => ?_⟩
  apply ((c_lim i).mul_const (v i)).congr'
  apply Filter.Eventually.of_forall
  intro n
  change z n i / (g ^ n * v i) * (v i) = z n i / g ^ n
  field_simp [ne_of_gt g_pos, ne_of_gt (v_pos i)]


open Finset

theorem SimplicialAveraging.largest_root {I : Type} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℝ) (v : I → ℝ) (g : ℝ) (anchor : I)
    (v_pos : ∀ i, 0 < v i) (eigen : B.mulVec v = g • v) (nonneg : ∀ i j, 0 ≤ B i j) :
    IsGreatest {r : ℝ | Polynomial.eval r B.charpoly = 0} g := by
  have eigen_characterization (a : ℝ) :
      Polynomial.eval a B.charpoly = 0 ↔ Module.End.HasEigenvalue B.toLin' a := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    rfl
  constructor
  · change Polynomial.eval g B.charpoly = 0
    apply (eigen_characterization g).mpr
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr eigen, ?_⟩
    intro hz
    have eq := congrFun hz anchor
    exact (ne_of_gt (v_pos anchor)) eq
  · intro r hr
    have is_eigen := (eigen_characterization r).mp hr
    obtain ⟨w, w_eigen, w_ne⟩ := is_eigen.exists_hasEigenvector
    let ratios := Finset.univ.image (fun i => |w i| / v i)
    have ratios_nonempty : ratios.Nonempty :=
      ⟨|w anchor| / v anchor, Finset.mem_image.mpr ⟨anchor, Finset.mem_univ _, rfl⟩⟩
    let maximum := ratios.max' ratios_nonempty
    obtain ⟨i, _, attaining⟩ :=
      Finset.mem_image.mp (show maximum ∈ ratios from Finset.max'_mem _ _)
    have bound (j : I) : |w j| ≤ maximum * v j :=
      (div_le_iff₀ (v_pos j)).mp
        (Finset.le_max' ratios _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    have exists_nonzero : ∃ j, w j ≠ 0 := by
      by_contra! all
      exact w_ne (funext all)
    obtain ⟨j, hj⟩ := exists_nonzero
    have max_pos : 0 < maximum :=
      (div_pos (abs_pos.mpr hj) (v_pos j)).trans_le
        (Finset.le_max' ratios _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    have attained : |w i| = maximum * v i := (div_eq_iff (ne_of_gt (v_pos i))).mp attaining
    have attained_pos : 0 < |w i| := by
      rw [attained]
      exact mul_pos max_pos (v_pos i)
    have row_w := congrFun (Module.End.mem_eigenspace_iff.mp w_eigen) i
    have row_v := congrFun eigen i
    change ∑ j, B i j * w j = r * w i at row_w
    change ∑ j, B i j * v j = g * v i at row_v
    have le : |r| * |w i| ≤ g * |w i| := calc
      |r| * |w i| = |∑ j, B i j * w j| := by rw [row_w, abs_mul]
      _ ≤ ∑ j, |B i j * w j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, B i j * |w j| := by simp only [abs_mul, abs_of_nonneg (nonneg i _)]
      _ ≤ ∑ j, B i j * (maximum * v j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bound j) (nonneg i j)
      _ = g * |w i| := by
        calc
          _ = maximum * ∑ j, B i j * v j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = _ := by rw [row_v, attained]; ring
    exact (le_abs_self r).trans ((mul_le_mul_iff_left₀ attained_pos).mp le)


theorem SimplicialGrowth.degreeClass_as_filters {V : Type} [DecidableEq V]
    (m k : ℕ) (graph : Finset (Finset V)) :
    SimplicialGrowth.degreeClass m k graph graph =
      (graph.filter (fun face => face.card = m)).filter
        (fun face => (SimplicialGrowth.cofaces graph face).card = k) := by
  ext face
  simp only [SimplicialGrowth.degreeClass, Finset.mem_filter]
  tauto

theorem wishpool_solution : wishpool_target_prop := by
  intro m m_pos V inst root fresh injective not_root
  let anchor : Fin m := ⟨0, by omega⟩
  let top : Fin m := ⟨m - 1, by omega⟩
  let B := SimplicialGrowth.matrix m
  let z := SimplicialGrowth.rankVector m root fresh
  have : Nonempty (Fin m) := ⟨anchor⟩
  have primitive : B.IsPrimitive := SimplicialGrowth.matrix_primitive m m_pos
  obtain ⟨g, v, g_pos, v_pos, eigen⟩ :=
    Matrix.exists_positive_eigenvector_of_primitive primitive primitive.nonneg
  have g_large : 1 < g := by
    have row := congrFun eigen anchor
    change ∑ j, B anchor j * v j = g * v anchor at row
    have diag : B anchor anchor = 2 := by
      norm_num [B, SimplicialGrowth.matrix, anchor]
    have diag_le : B anchor anchor * v anchor ≤ ∑ j, B anchor j * v j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (primitive.nonneg anchor j) (v_pos j).le)
        (Finset.mem_univ anchor)
    rw [diag, row] at diag_le
    have two_le : 2 ≤ g := (mul_le_mul_iff_left₀ (v_pos anchor)).mp diag_le
    linarith
  refine ⟨g, g_large, SimplicialAveraging.largest_root B v g anchor v_pos eigen primitive.nonneg, ?_⟩
  obtain ⟨step, _, pow_pos⟩ := primitive.exists_pos_pow
  have start_pos : 0 < z 0 anchor := by
    change 0 < ((({{root}} : Finset (Finset V)).filter
      (fun face => face.card = anchor.val + 1)).card : ℝ)
    apply Nat.cast_pos.mpr
    apply Finset.card_pos.mpr
    exact ⟨{root}, by simp [anchor]⟩
  have start_nonneg (i : Fin m) : 0 ≤ z 0 i := by
    unfold z SimplicialGrowth.rankVector
    positivity
  obtain ⟨c, c_pos, norm_lim⟩ := SimplicialAveraging.normalized_converges
    z B v g g_pos v_pos eigen primitive.nonneg step pow_pos anchor start_nonneg start_pos
    (SimplicialGrowth.rank_matrix_step m root fresh injective not_root)
  have normalized := norm_lim top
  have top_rank : top.val + 1 = m := Nat.sub_add_cancel m_pos
  have normalized_count : Tendsto (fun n =>
      (((SimplicialGrowth.generation m root fresh n).filter
        (fun face => face.card = m)).card : ℝ) / g ^ n) atTop (𝓝 (c * v top)) := by
    simpa only [z, SimplicialGrowth.rankVector, top_rank] using normalized
  have result := SimplicialGrowth.limiting_mass_for_generation m m_pos root fresh
    injective not_root g (c * v top) g_large (mul_pos c_pos (v_pos top)) normalized_count
  simp only [SimplicialGrowth.degreeClass_as_filters] at result
  exact result
