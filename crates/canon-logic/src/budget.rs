//! Per-process search policy. Install before constructing a Logic so cached
//! searches and every explanation in one run see the same policy.
use std::sync::OnceLock;

/// An open-ended range, recursive descent or rewrite loop can diverge
/// even on a small input. These parameters need an explicit finite value.
fn requires_finite(name: &str) -> bool {
  matches!(
    name,
    "depth"
      | "binder_top"
      | "domain"
      | "wider_domain"
      | "small_numbers"
      | "choice_depth"
      | "number_steps"
      | "number_branch_steps"
      | "rewrite_fuel"
      | "tableau_rounds"
      | "tableau_splits"
      | "sequents"
      | "ground_vars"
      | "wider_vars"
  )
}

macro_rules! budgets {
  ($($name:ident: $ty:ty = $value:expr,)+) => {
    #[derive(Debug)]
    pub struct Budgets {
      $(pub $name: $ty,)+
    }

    impl Budgets {
      pub const DEFAULT: Self = Self { $($name: $value,)+ };
    }

    impl Default for Budgets {
      fn default() -> Self {
        Self::DEFAULT
      }
    }

    impl Budgets {
      /// Set a single effort allowance. Numeric values are always positive.
      pub fn set(&mut self, setting: &str) -> Result<(), String> {
        let Some((key, value)) = setting.split_once('=') else {
          return Err("expected NAME=VALUE after --budget".into());
        };
        match key {
          $(stringify!($name) => {
            self.$name = if value == "unlimited" && !requires_finite(key) {
              <$ty>::MAX
            } else {
              value.parse::<$ty>().ok().filter(|&n| n > 0)
                .ok_or_else(|| format!("{key} needs a positive integer fitting {}", stringify!($ty)))?
            };
          },)+
          _ => return Err(format!("unknown budget {key:?}. Run canon budgets for names.")),
        }
        Ok(())
      }

      /// Effective settings in stable order for the CLI.
      pub fn settings(&self) -> Vec<(&'static str, u128)> {
        vec![$((stringify!($name), self.$name as u128),)+]
      }
    }
  };
}

budgets! {
  apart: usize = 8,
  argument_calls: usize = 32,
  arithmetic_atoms: usize = 64,
  arithmetic_instances: usize = 2_000,
  binder_top: u128 = 60,
  bound_subjects: usize = 8,
  bounds: usize = 3,
  bridge_candidates: usize = 400,
  bridges: usize = 3,
  chance_alternatives: usize = 64,
  chance_rows: usize = 4000,
  chance_terms: usize = 400,
  chance_ways: usize = 8,
  choice_depth: usize = 64,
  comparison_terms: usize = 12,
  count_tries: u128 = 300,
  counting_equalities: usize = 4000,
  diff_changes: usize = 24,
  depth: u32 = canon_kernel::MAX_DEPTH,
  domain: usize = 3,
  equality_lemmas: usize = 60,
  explicit_instances: usize = 1024,
  ground_vars: u64 = 1 << 22,
  linear_checks: usize = 20_000,
  linear_combinations: usize = 60_000,
  linear_constants: usize = 6,
  linear_cuts: usize = 12,
  linear_lemmas: usize = 256,
  linear_rows: usize = 3_000,
  linear_unknowns: usize = 5,
  lint_trim: usize = 12,
  multiply_cost: u64 = 5_000_000,
  number_candidates: usize = 40,
  number_branch_steps: usize = 2,
  number_facts: usize = 160,
  number_steps: usize = 6,
  number_tries: usize = 4096,
  paired_terms: usize = 40,
  proof_instances: usize = 400,
  quantifier_lemmas: usize = 300,
  readings: usize = 16,
  rewrite_fuel: usize = 100_000,
  rule_instances: usize = 64,
  sequents: usize = 4_000,
  small_numbers: u128 = 12,
  support_calls: usize = 32,
  tableau_equalities: usize = 300,
  tableau_lemmas: usize = 700,
  tableau_rounds: usize = 4,
  tableau_splits: usize = 20_000,
  tableau_witnesses: usize = 24,
  wider_domain: usize = 5,
  wider_vars: u64 = 3000,
}

static POLICY: OnceLock<Budgets> = OnceLock::new();

pub fn get() -> &'static Budgets {
  POLICY.get_or_init(Budgets::default)
}

pub fn install(policy: Budgets) -> Result<(), &'static str> {
  POLICY
    .set(policy)
    .map_err(|_| "search policy already initialized")
}
