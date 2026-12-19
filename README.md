# The price of the last unit

[Read the 13-page paper](main.pdf) · [Granular assumption record](ASSUMPTIONS.md) · [Kernel audit](axioms.txt) · [Exact checks](verification.txt)

The paper studies a finite batch of independent unit-demand buyers, irrevocable allocation, identical units and a fixed arrival permutation. A common welfare threshold can be used as a money price. The corresponding revenue mechanism uses a common **ironed score** threshold and personalized money prices.

## Results

- The one-unit threshold at half the expected offline maximum guarantees one half, uniformly in the order and tie probability. Two draws give a sharp family with ratio `1/(2-p)` for every real `0 < p < 1`.
- For `k >= 2`, the balanced rule guarantees at least `1/2 + (n*(k-2)+k)/(6*n*k+12*n+2*k)`. A stronger cubic certificate uses capped-sales moments. These are lower bounds. A zero threshold attains the entire optimum when `k >= n`.
- The finite optimal auction is derived from the price menu with no regularity assumption. Critical payments attain the deterministic DSIC and ex-post IR optimum. A separate upper bound for BIC interim rules assumes the stated marginal consistency condition.
- The price offers match the optimal revenue exactly when every expected continuation loss vanishes. The order and capacity formulas hold with offers fixed. Arrival order may be adversarially fixed before sampling. Correlated draws, delays chosen by buyers and variable job sizes are outside the model.

## Proof map

| Source | Purpose |
|---|---|
| [Base](Prophet/Base.lean) and [Sales](Prophet/Sales.lean) | Product laws, optimizer, online recursion, balanced decomposition |
| [Moments](Prophet/Moments.lean) and [Balance](Prophet/Balance.lean) | Capped-sales moments, atom handling, uniform finite bounds |
| [Iron](Prophet/Iron.lean) and [Revenue](Prophet/Revenue.lean) | Price slopes, ironing, single-buyer IC and price implementation |
| [Auction](Prophet/Auction.lean) and [Interim](Prophet/Interim.lean) | Critical-payment auction, truthful ceiling, interim extension |
| [Regret](Prophet/Regret.lean) and [Sharp](Prophet/Sharp.lean) | Equality, tight family, permutation and capacity effects |
| [Offers](Prophet/Offers.lean) | Actual money receipts and the revenue witness |

The Lean lists put the last arrival first. The Python verifier uses chronological lists. [Full signatures](hypotheses.txt) and [the audit commands](Audit.lean) cover all 100 theorem declarations. The economic hypotheses are in the types and definitions. No proof holes, custom axioms or native decision shortcuts are used.

## Reproduce

Use Lean and Mathlib 4.33.1 with the supplied manifest. Install Python 3.10 or newer, Bash, Tectonic, Poppler utilities, GNU coreutils and grep. The reference run used Python 3.14.8 and Tectonic 0.17.0 with its cached TeX bundle. For an uncached installation, first provision the pinned Mathlib dependencies and the matching Tectonic bundle. The script runs Tectonic in cache-only deterministic mode.

```sh
bash build.sh
```

This runs Lake, regenerates and checks the audit and assumptions, runs the independent exact calculations, typesets the manuscript and checks every distributed file against [the manifest](SHA256SUMS.txt). Use `python3 verify.py` by itself to reproduce the exact checks and both TikZ figures with no external Python packages. Assertions must be enabled. All reported decimal values are rounded for display. Price brackets and cubic tests use rational endpoints.

The manifest covers the distribution, omitting itself and Lake's transient build and dependency cache. Byte identity applies to the reference toolchain and TeX bundle. The [scope note](OVERLAP.md) distinguishes the contribution from earlier work.
