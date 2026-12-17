# Research notes and scope

> **Research drafts under verification.** These notes include exploratory calculations, special cases and lower bounds for restricted models. Each entry describes its own evidence. The Lean results in the [verification guide](../README.md) have a separate scope.

[Current results](../../README.md) · [Verification guide](../README.md)

## Other results

| Topic | Scope and evidence |
| --- | --- |
| [Sparse matrices plus a low-rank term](../related/structured/Sparse_Plus_Rank.pdf) | Proposed subexponential ring-operation bound given the support and the factors, subject to the growth conditions in the note. [Finite tests](../related/structured/README.md). |
| [Table width](../related/width/Schechter_Width.pdf) and [schedule barrier](Permanent_Schedule_Barrier.pdf) | Restricted schedules on a profile of blocks of sizes 5 and 22 over the rationals. The lower bounds apply only to the specified representation and do not rule out the nested-cover construction. [Interval checks](../related/width/README.txt). |
| [Modular computation](../related/modular/Permanent_Modular_Circuits.pdf) | The proposed sub-1.88 base requires the displayed modulus to annihilate the ring. A separate result covers a partial sum. Neither gives a general sub-1.88 ABP. |
| [Three tables](../related/modular/Permanent_Three_Tables.pdf) | Separates table preparation from the cost of contracting them. The lower estimate concerns a generic contraction. [Checks and assumptions](../related/modular/README.md). |
| [Profile bounds and scan barriers](Permanent_Six_Tracks.pdf) | The $1.83996^n$ example concerns a profile with three quarters of its rows in 4-blocks and one quarter in 18-blocks. |

## Development of the general bound

These are historical manuscripts for context. Earlier constants, references to files in earlier experimental packages and open questions describe the state of the work at the time of each note. The two current [reproduction packages](../README.md) contain the inputs used for the headline results.

| Step | Contribution |
| --- | --- |
| [Original circuit](../../proof/Permanent_Circuit.pdf) and [ABP supplement](../../proof/Permanent_ABP.pdf) | Two tables, weighted moments, reversal of the shared right computation and a determinant representation. |
| [Hash orders](../hash-orders/Permanent_Hash_Orders.pdf) and [adaptive splitting](Permanent_Adaptive_Splits.pdf) | Repricing of the Lean certificate and separate approaches to generating row orders. |
| [Moving cut](Permanent_Moving_Cut.pdf), [fraction order](Permanent_Fraction_Order.pdf) and [rate limits](Permanent_Rate_Limits.pdf) | Change when the tables meet and how ordinary blocks are visited. |
| [ABPs and cuts](Permanent_ABP_and_Cuts.pdf) and [refinement](Permanent_Refinement.pdf) | Combine schedule families and analyze the cost between checkpoints. |
| [Rank rules](../nested-covers/Mask_Covers.pdf) and [sweeps](Permanent_Sweeps.pdf) | Trigger on an order statistic. The two-region obstruction uses restricted hypotheses. |
| [Conditional promotion](Conditional_Promotion.pdf) | Classify blocks by their realized split across a cut. The draft gives a global rate of 0.938900000. |
| [Nested covers](../nested-covers/Mask_Covers.pdf) | Retain a sequence of covering sets and discard row information in stages. The current global rate is 0.932750000. |

Run `sh research/related/check.sh` from the repository root for the separate sparse, width, modular and three-table numerical checks. These tests are independent of the global numerical certificate.
