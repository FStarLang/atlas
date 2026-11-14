.DEFAULT_GOAL := audit
ATLAS_ROOT := $(abspath ../../..)
CACHE_DIR := $(abspath _cache)
BUILD_DIR := $(abspath _build)
FSTAR_EXE := $(ATLAS_ROOT)/tools/everparse/opt/FStar/bin/fstar.exe
override ADMIT :=

include $(ATLAS_ROOT)/tools/hacl-pulse/mk/common.mk

ROOTS := Hacl.Hash.SHA2 Hacl.HMAC Hacl.HKDF Hacl.Curve25519 \
	Spec.HPKE.Correctness Spec.Ed25519.Order Spec.Group.ECDSA
FSTAR_FILES := $(foreach dir,$(INCLUDE_DIRS),$(foreach root,$(ROOTS),$(wildcard $(dir)/$(root).fst)))

include $(ATLAS_ROOT)/tools/hacl-pulse/mk/verify.mk

.depend: Makefile

.PHONY: audit
audit: $(ALL_CHECKED_FILES)
