use super::{Item, Lookup, NameIndex, Resolver, Scope, Span, diag, own_name};

impl NameIndex {
    pub(super) fn index_declarations<'a>(items: impl IntoIterator<Item = &'a Item>) -> Self {
        let mut index = Self::default();
        for item in items.into_iter().filter(|item| !matches!(item, Item::Test(_) | Item::Law(_) | Item::Use(_))) {
            let namespace = item.namespace_path();
            let scope = Scope { namespace: namespace.to_vec(), visibility: item.visibility() };
            let mut names = vec![item.name()];
            if let Item::Choice(choice) = item {
                names.extend(choice.variants.iter().map(|variant| variant.name.as_str()));
            }
            for (i, name) in names.into_iter().enumerate() {
                let qualified = own_name(namespace, name);
                if i > 0 && !name.contains("::") {
                    let owner = item.qualified_name();
                    let full = format!("{owner}::{name}");
                    index.owners.entry(qualified.clone()).or_default().insert(owner);
                    index.aliases.insert(full.clone(), qualified.clone());
                    index.variants.insert(full, scope.clone());
                }
                if !namespace.is_empty() {
                    index.short.entry(name.to_string()).or_insert_with(|| qualified.clone());
                }
                let map = match (i, item.namespace()) {
                    (0, "type") => &mut index.types,
                    (0, _) => &mut index.values,
                    _ => &mut index.variants,
                };
                map.insert(qualified.clone(), scope.clone());
                if i == 0 && matches!(item, Item::Record(_)) {
                    index.records.insert(qualified);
                }
            }
        }
        index
    }


    pub(super) fn declaration(&self, owner: &str, short: String) -> String {
        if self.owners.get(&short).is_some_and(|set| set.len() > 1) {
            let leaf = short.rsplit("::").next().unwrap_or_default();
            format!("{owner}::{leaf}")
        } else {
            short
        }
    }
}

impl Resolver<'_> {
    pub(super) fn constructor(&mut self, name: &mut String, span: Span, lookup: Lookup) {
        if lookup == Lookup::Callee && self.index.records.contains(name) { return; }
        if let Some(short) = self.index.aliases.get(name) {
            if self.index.owners[short].len() == 1 { name.clone_from(short); }
        } else if lookup != Lookup::Pattern && let Some(owners) = self.index.owners.get(name)
            && owners.len() > 1
        {
            let leaf = name.rsplit("::").next().unwrap_or_default();
            let choices = owners.iter().map(|o| format!("`{o}::{leaf}`")).collect::<Vec<_>>();
            self.diags.push(diag(&self.symbol, span,
                format!("ambiguous variant `{name}`; qualify as {}", choices.join(" or ")), None));
        }
    }
}
