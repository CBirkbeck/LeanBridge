import Verso
import VersoManual
import VersoBlueprint
import LeanBridgeBlueprint.Chapters.WorkTrackerNothingToFormalise
import LeanBridgeBlueprint.Chapters.WorkTrackerFormalisedInMathlib
import LeanBridgeBlueprint.Chapters.WorkTrackerFormalisedInTauCeti
import LeanBridgeBlueprint.Chapters.WorkTrackerFormalisedInLeanbridge
import LeanBridgeBlueprint.Chapters.WorkTrackerWaitingForBump
import LeanBridgeBlueprint.Chapters.WorkTrackerPartiallyInMathlib
import LeanBridgeBlueprint.Chapters.WorkTrackerPartiallyInTauCeti
import LeanBridgeBlueprint.Chapters.WorkTrackerPartiallyInLeanbridge
import LeanBridgeBlueprint.Chapters.WorkTrackerStatedInRoadmap
import LeanBridgeBlueprint.Chapters.WorkTrackerToBeFormalised
import LeanBridgeBlueprint.Chapters.WorkTrackerLmfdbIssues
import LeanBridgeBlueprint.Chapters.WorkTrackerGithubIssues

open Verso.Genre
open Verso.Genre.Manual

#doc (Manual) "Work tracker" =>

All 1725 LMFDB knowls (snapshot of 28 October 2026) by status against Mathlib 'a7bad5ae' and Tau Ceti 'e615ac61' (LeanBridge's pins since the v4.37.0-rc2 bump of 15 December 2026) and their latest main, as of 16 December 2026. 1420 are in the blueprint.

Every LMFDB knowl, the site ones included, by its status: formalised (in Mathlib, Tau Ceti or LeanBridge), partly formalised with what still blocks it and how hard that looks, waiting for the Tau Ceti bump, or not yet formalised. Then the errors found in the knowl texts, and the GitHub issues.

* Nothing to formalise: 305
* Formalised in Mathlib: 205
* Formalised in Tau Ceti: 100
* Formalised in LeanBridge: 637
* Waiting for bump: 0
* Partially in Mathlib: 18
* Partially in Tau Ceti: 48
* Partially in LeanBridge: 353
* Stated in roadmap: 31
* To be formalised: 28
* LMFDB issues: 659
* GitHub issues: 44

{include 1 LeanBridgeBlueprint.Chapters.WorkTrackerNothingToFormalise}

{include 1 LeanBridgeBlueprint.Chapters.WorkTrackerFormalisedInMathlib}

{include 1 LeanBridgeBlueprint.Chapters.WorkTrackerFormalisedInTauCeti}

{include 1 LeanBridgeBlueprint.Chapters.WorkTrackerFormalisedInLeanbridge}

{include 1 LeanBridgeBlueprint.Chapters.WorkTrackerWaitingForBump}

{include 1 LeanBridgeBlueprint.Chapters.WorkTrackerPartiallyInMathlib}

{include 1 LeanBridgeBlueprint.Chapters.WorkTrackerPartiallyInTauCeti}

{include 1 LeanBridgeBlueprint.Chapters.WorkTrackerPartiallyInLeanbridge}

{include 1 LeanBridgeBlueprint.Chapters.WorkTrackerStatedInRoadmap}

{include 1 LeanBridgeBlueprint.Chapters.WorkTrackerToBeFormalised}

{include 1 LeanBridgeBlueprint.Chapters.WorkTrackerLmfdbIssues}

{include 1 LeanBridgeBlueprint.Chapters.WorkTrackerGithubIssues}
